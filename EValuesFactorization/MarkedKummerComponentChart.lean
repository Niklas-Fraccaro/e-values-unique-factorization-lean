import EValuesFactorization.KummerDeckEquiv
import EValuesFactorization.MarkedComponentQuotient

/-! The exact Kummer generator fixes the finite component chart. -/

open scoped TensorProduct Matrix

namespace EValuesFactorization

open WideE LaurentPolynomial

universe u

variable {k S H : Type u} [Field k] [IsAlgClosed k] [CommRing S] [CommRing H]
  [Algebra k S] [Algebra (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) S]
  [HopfAlgebra k H] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => KummerExtension k q

set_option maxHeartbeats 850000 in
/-- To descend the marked Kummer map to a frame quotient, it suffices to
check the original coaction on the prescribed Kummer generator. -/
theorem exists_coverFrameSubalgebraFactor_of_kummerCoordinate
    {J β : Type u} [CommRing J] [Algebra k J] [Fintype β] [DecidableEq β]
    (T : AffineHopfTorsor k R S H) (j : J →ₐ[k] H) (hj : Function.Injective j)
    (U : (Matrix β β J)ˣ) (Y : (Matrix β β S)ˣ)
    (hU : Algebra.adjoin k (Set.range fun ij : β × β => U.val ij.1 ij.2) = ⊤)
    (hY : Y.val.map T.coaction.toRingHom =
      Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
        U.val.map ((Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).comp j).toRingHom)
    (f : Q →ₐ[R] S) (hq : 0 < q)
    (hβ : ∃ z : S ⊗[k] J, Algebra.TensorProduct.map (AlgHom.id S S) j z =
      T.coaction (f (KummerExtension.power k q 1))) :
    ∃ g : Q →ₐ[R] coverFrameSubalgebra R Y, (coverFrameSubalgebra R Y).val.comp g = f := by
  let F := Algebra.TensorProduct.map (AlgHom.id S S) j
  let A := (F.range.restrictScalars R).comap (T.coaction.comp f)
  let c := KummerExtension.adjoinRootEquiv k q hq
  let z := KummerExtension.power k q 1
  have hImage : c.toAlgHom '' {AdjoinRoot.root (KummerExtension.polynomial k q)} = {z} := by
    rw [Set.image_singleton]
    exact congrArg (fun x : Q => ({x} : Set Q)) (KummerExtension.adjoinRootEquiv_root k q hq)
  have hGen : Algebra.adjoin R ({z} : Set Q) = ⊤ := by
    rw [← hImage, Algebra.adjoin_image, AdjoinRoot.adjoinRoot_eq_top, Algebra.map_top]
    exact (AlgHom.range_eq_top c.toAlgHom).mpr c.surjective
  have hA : Algebra.adjoin R ({z} : Set Q) ≤ A := by
    apply Algebra.adjoin_le
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hβ
  apply exists_coverFrameSubalgebraFactor T j hj U Y hU hY f
  intro a
  exact hA (hGen.symm ▸ Algebra.mem_top)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The marked Kummer generator and its component character identify the
finite component torsor inside the given algebra. -/
theorem exists_equiv_markedKummerComponentQuotient (T : AffineHopfTorsor k R S H)
    (G : ComponentHopfPresentation k H) (ix : G.Index ≃ Fin q)
    (f : Q →ₐ[R] S) (hf : Function.Injective f)
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (hβ : letI := T.group_finiteType
      T.coaction (f (KummerExtension.power k q 1)) =
        f (KummerExtension.power k q 1) ⊗ₜ[k] G.inclusion (fun i => ζ ^ (ix i).val)) :
    ∃ c : Q ≃ₐ[R] componentTorsorQuotient T G,
      (componentTorsorQuotient T G).val.comp c.toAlgHom = f := by
  classical
  letI := T.group_finiteType
  letI := G.index_finite
  letI : Algebra Q S := f.toRingHom.toAlgebra
  letI : IsScalarTower R Q S := IsScalarTower.of_algHom f
  obtain ⟨eK, heK⟩ := exists_kummerSplitChart hq ζ hζ
  let c₀ := Algebra.TensorProduct.cancelBaseChange R Q S S Q
  let c₁ := Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) eK
  let c₂ := Algebra.TensorProduct.piRight Q S S (fun _ : Fin q => Q)
  let c₃ := AlgEquiv.piCongrRight (fun _ : Fin q => Algebra.TensorProduct.rid Q S S)
  let t : (S ⊗[R] Q) ≃ₐ[S] (Fin q → S) := c₀.symm.trans (c₁.trans (c₂.trans c₃))
  let swap : (Fin q → S) ≃ₐ[S] (G.Index → S) :=
    { toFun := fun x i => x (ix i)
      invFun := fun x i => x (ix.symm i)
      left_inv := fun x => funext (fun i => congrArg x (ix.apply_symm_apply i))
      right_inv := fun x => funext (fun i => congrArg x (ix.symm_apply_apply i))
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let p : (S ⊗[k] (G.Index → k)) ≃ₐ[S] (G.Index → S) :=
    (Algebra.TensorProduct.piRight k S S (fun _ : G.Index => k)).trans
      (AlgEquiv.piCongrRight (fun _ : G.Index => Algebra.TensorProduct.rid k S S))
  have hP (a : S) (u : G.Index → k) (i : G.Index) :
      p (a ⊗ₜ[k] u) i = algebraMap k S (u i) * a := by
    change (Algebra.TensorProduct.rid k S S)
      ((Algebra.TensorProduct.piRight k S S (fun _ : G.Index => k)) (a ⊗ₜ[k] u) i) = _
    rw [Algebra.TensorProduct.piRight_tmul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def]
  let e := t.trans (swap.trans p.symm)
  let z := KummerExtension.power k q 1
  have hK (i : Fin q) : eK ((1 : Q) ⊗ₜ[R] z) i = algebraMap k Q (ζ ^ i.val) * z := by
    rw [heK, one_mul, kummerDeckFromRoot_coordinate]
  have hZ : e ((1 : S) ⊗ₜ[R] z) = f z ⊗ₜ[k] (fun i => ζ ^ (ix i).val) := by
    apply p.injective
    change p (p.symm (swap (t ((1 : S) ⊗ₜ[R] z)))) = _
    rw [p.apply_symm_apply]
    funext i
    rw [hP]
    change c₃ (c₂ (c₁ (c₀.symm ((1 : S) ⊗ₜ[R] z)))) (ix i) = _
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change c₃ (c₂ ((1 : S) ⊗ₜ[Q] eK ((1 : Q) ⊗ₜ[R] z))) (ix i) = _
    rw [Algebra.TensorProduct.piRight_tmul]
    change Algebra.TensorProduct.rid Q S S ((1 : S) ⊗ₜ[Q] eK ((1 : Q) ⊗ₜ[R] z) (ix i)) = _
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one, hK]
    change f (algebraMap k Q (ζ ^ (ix i).val) * z) = algebraMap k S (ζ ^ (ix i).val) * f z
    rw [map_mul, show f (algebraMap k Q (ζ ^ (ix i).val)) =
      algebraMap k S (ζ ^ (ix i).val) from (f.restrictScalars k).commutes _]
  let M := Algebra.TensorProduct.map (AlgHom.id S S) G.inclusion
  let f₀ := M.comp e.toAlgHom
  let f₁ := T.chart.symm.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id S S) f)
  let i : Q →ₐ[R] S ⊗[R] Q := Algebra.TensorProduct.includeRight
  have hRight : (f₀.restrictScalars R).comp i = (f₁.restrictScalars R).comp i := by
    apply kummerExtension_algHom_ext hq
    change M (e ((1 : S) ⊗ₜ[R] z)) = T.chart.symm ((1 : S) ⊗ₜ[R] f z)
    rw [hZ, T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
    change (Algebra.TensorProduct.map (AlgHom.id S S) G.inclusion)
      (f z ⊗ₜ[k] (fun i => ζ ^ (ix i).val)) = T.coaction (f z)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact hβ.symm
  have hF (w : S ⊗[R] Q) : f₀ w = f₁ w := by
    have h : f₀.restrictScalars R = f₁.restrictScalars R := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro s
        exact (f₀.commutes s).trans (f₁.commutes s).symm
      · exact hRight
    exact DFunLike.congr_fun h w
  exact exists_equiv_markedComponentQuotient T G f hf e hF

end EValuesFactorization
