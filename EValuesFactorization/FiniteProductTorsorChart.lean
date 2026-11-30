import EValuesFactorization.FiniteTensorBaseChange
import EValuesFactorization.ProductTorsorChart

/-! Simultaneous comparison of finitely many factors of an affine torsor. -/

noncomputable section

open scoped TensorProduct
open TensorProduct WideE

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule

section FiniteProduct

variable {ι k B S H : Type*} [Fintype ι] [CommRing k] [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] [HopfAlgebra k H]
  {C J : ι → Type*} [∀ i, CommRing (C i)] [∀ i, CommRing (J i)]
  [∀ i, Algebra k (C i)] [∀ i, Algebra B (C i)] [∀ i, IsScalarTower k B (C i)]
  [∀ i, HopfAlgebra k (J i)]

set_option maxHeartbeats 600000 in
/-- Compatible maps from all the factor torsors induce the finite tensor
presentation of the product torsor. -/
theorem affineTorsor_finiteProduct_tensor_equiv (T : AffineHopfTorsor k B S H)
    (Tᵢ : ∀ i, AffineHopfTorsor k B (C i) (J i)) (p : ∀ i, C i →ₐ[B] S)
    (j : ∀ i, J i →ₐ[k] H) (hGroup : Function.Bijective (finiteTensorLift j))
    (h : ∀ i x, T.coaction (p i x) =
      Algebra.TensorProduct.map ((p i).restrictScalars k) (j i) ((Tᵢ i).coaction x)) :
    ∃ e : (⨂[B] i, C i) ≃ₐ[B] S, ∀ z : ∀ i, C i,
      e (PiTensorProduct.tprod B z) = ∏ i, p i (z i) := by
  classical
  let A := (⨂[B] i, C i)
  let f : A →ₐ[B] S := finiteTensorLift p
  let fS : S ⊗[B] A →ₐ[S] S ⊗[B] S := Algebra.TensorProduct.map (AlgHom.id S S) f
  let F := T.chart.symm.toAlgHom.comp fS
  let eH := AlgEquiv.ofBijective (finiteTensorLift j) hGroup
  let e : S ⊗[B] A ≃ₐ[S] S ⊗[k] H :=
    (finiteTensorBaseChangeEquiv (R := B) (A := C) S).trans
      ((finiteTensorCongr fun i => factorChartAt (Tᵢ i) (p i)).trans
        ((finiteTensorBaseChangeEquiv (R := k) (A := J) S).symm.trans
          (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) eH)))
  have hFᵢ (i : ι) (x : C i) :
      F ((1 : S) ⊗ₜ[B] PiTensorProduct.singleAlgHom (R := B) (A := C) i x) = T.coaction (p i x) := by
    change T.chart.symm (fS ((1 : S) ⊗ₜ[B] PiTensorProduct.singleAlgHom i x)) = _
    simp only [fS, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, f,
      T.chart_symm_apply, ← Algebra.TensorProduct.one_def, one_mul]
    exact congrArg T.coaction (finiteTensorLift_single (R := B) p i x)
  have hEᵢ (i : ι) (x : C i) :
      e ((1 : S) ⊗ₜ[B] PiTensorProduct.singleAlgHom (R := B) (A := C) i x) = T.coaction (p i x) := by
    simp only [e, AlgEquiv.trans_apply]
    rw [finiteTensorBaseChangeEquiv_include (R := B) (A := C) S (i := i) x]
    rw [finiteTensorCongr_single (R := S) (fun l => factorChartAt (Tᵢ l) (p l)) i
      ((1 : S) ⊗ₜ[B] x)]
    rw [finiteTensorBaseChangeEquiv_symm_single (R := k) (A := J) S (i := i)
      (factorChartAt (Tᵢ i) (p i) ((1 : S) ⊗ₜ[B] x))]
    let inc := PiTensorProduct.singleAlgHom (R := k) (A := J) i
    have hInc : eH.toAlgHom.comp inc = j i := AlgHom.ext (finiteTensorLift_single j i)
    have hMerge :
        (Algebra.TensorProduct.map (AlgHom.id S S) eH.toAlgHom).comp
          (Algebra.TensorProduct.map (AlgHom.id S S) inc) =
        Algebra.TensorProduct.map (AlgHom.id S S) (j i) := by
      rw [← Algebra.TensorProduct.map_id_comp, hInc]
    change ((Algebra.TensorProduct.map (AlgHom.id S S) eH.toAlgHom).comp
      (Algebra.TensorProduct.map (AlgHom.id S S) inc)) (factorChartAt (Tᵢ i) (p i) ((1 : S) ⊗ₜ[B] x)) = _
    rw [hMerge, factorChartAt_one_tmul, h i]
    have hMap := Algebra.TensorProduct.map_comp
      (AlgHom.id k S) ((p i).restrictScalars k) (j i) (AlgHom.id k (J i))
    simpa only [AlgHom.comp_apply, AlgHom.id_comp, AlgHom.comp_id] using
      (AlgHom.congr_fun hMap ((Tᵢ i).coaction x)).symm
  have hF : F = e.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · exact AlgHom.ext fun s => (F.commutes s).trans (e.commutes s).symm
    · apply PiTensorProduct.algHom_ext (R := B) (A := C)
      intro i
      exact AlgHom.ext fun x => (hFᵢ i x).trans (hEᵢ i x).symm
  have hBase : Function.Bijective (f.toLinearMap.lTensor S) := by
    change Function.Bijective fS
    constructor
    · intro x y hxy
      apply e.injective
      have he : F x = F y := congrArg T.chart.symm hxy
      rw [hF] at he
      exact he
    · intro y
      obtain ⟨x, hx⟩ := e.surjective (T.chart.symm y)
      refine ⟨x, T.chart.symm.injective ?_⟩
      change F x = T.chart.symm y
      rw [hF]
      exact hx
  letI := T.faithfullyFlat
  refine ⟨AlgEquiv.ofBijective f
    ⟨(Module.FaithfullyFlat.lTensor_injective_iff_injective B S f.toLinearMap).mp hBase.1,
      (Module.FaithfullyFlat.lTensor_surjective_iff_surjective B S f.toLinearMap).mp hBase.2⟩, ?_⟩
  exact finiteTensorLift_tprod p

end FiniteProduct

end EValuesFactorization
