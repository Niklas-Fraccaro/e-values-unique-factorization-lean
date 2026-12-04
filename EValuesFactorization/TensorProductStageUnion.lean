import EValuesFactorization.ValueTensorStages

/-! Products of aligned finite subalgebras give the tensor product of their unions. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

variable {k C : Type*} [Field k] [CommRing C] [Algebra k C]

private def stageComapSupEquiv (S : ℕ → Subalgebra k C) (n : ℕ) :
    (S n).comap (⨆ i, S i).val ≃ₐ[k] S n := by
  let R : Subalgebra k C := ⨆ i, S i
  let f : (S n).comap R.val →ₐ[k] S n :=
    (R.val.comp ((S n).comap R.val).val).codRestrict (S n) fun x => x.property
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : S n => (z : C)) he
  · intro x
    exact ⟨⟨⟨x, le_iSup S n x.property⟩, x.property⟩, rfl⟩

set_option maxHeartbeats 850000 in
/-- If multiplication is injective on the aligned tensor stages and their
images exhaust the target, multiplication identifies the tensor of the
unions with the target. -/
theorem bijective_tensorProduct_of_stageProducts
    (S T : ℕ → Subalgebra k C) (hS : Monotone S) (hT : Monotone T)
    (hInj : ∀ n, Injective (Algebra.TensorProduct.productMap (S n).val (T n).val))
    (hCover : ∀ x : C, ∃ n y, Algebra.TensorProduct.productMap (S n).val (T n).val y = x) :
    Bijective (Algebra.TensorProduct.productMap (⨆ n, S n).val (⨆ n, T n).val) := by
  let R : Subalgebra k C := ⨆ n, S n
  let U : Subalgebra k C := ⨆ n, T n
  let S' (n : ℕ) := (S n).comap R.val
  let T' (n : ℕ) := (T n).comap U.val
  let f := Algebra.TensorProduct.productMap R.val U.val
  have hS' : Monotone S' := fun n m h x hx => hS h hx
  have hT' : Monotone T' := fun n m h x hx => hT h hx
  have hR (a : R) : ∃ n, a ∈ S' n := by
    have ha := a.property
    change (a : C) ∈ (↑(⨆ n, S n) : Set C) at ha
    rw [Subalgebra.coe_iSup_of_directed hS.directed_le] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact ⟨n, hn⟩
  have hU (a : U) : ∃ n, a ∈ T' n := by
    have ha := a.property
    change (a : C) ∈ (↑(⨆ n, T n) : Set C) at ha
    rw [Subalgebra.coe_iSup_of_directed hT.directed_le] at ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact ⟨n, hn⟩
  let e (n : ℕ) := Algebra.TensorProduct.congr (stageComapSupEquiv S n) (stageComapSupEquiv T n)
  have hComp (n : ℕ) :
      f.comp (finiteTensorStageMap (S' n) (T' n)) =
        (Algebra.TensorProduct.productMap (S n).val (T n).val).comp (e n).toAlgHom :=
    Algebra.TensorProduct.ext' fun _ _ => rfl
  constructor
  · change Injective f.toLinearMap
    apply (injective_iff_map_eq_zero f.toLinearMap).mpr
    intro x hx
    obtain ⟨n, y, rfl⟩ := finiteTensorStageMap_cover S' T' hS' hT' hR hU x
    let m := finiteTensorStageMap (S' n) (T' n)
    have hm : Injective (f.comp m) := by
      rw [hComp n]
      exact (hInj n).comp (e n).injective
    exact (congrArg m (hm (show (f.comp m) y = (f.comp m) 0 from
      hx.trans ((f.comp m).map_zero).symm))).trans m.map_zero
  · intro x
    obtain ⟨n, y, hy⟩ := hCover x
    refine ⟨finiteTensorStageMap (S' n) (T' n) ((e n).symm y), ?_⟩
    have h := DFunLike.congr_fun (hComp n) ((e n).symm y)
    change f (finiteTensorStageMap (S' n) (T' n) ((e n).symm y)) =
      Algebra.TensorProduct.productMap (S n).val (T n).val (e n ((e n).symm y)) at h
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.trans hy

end

end EValuesFactorization
