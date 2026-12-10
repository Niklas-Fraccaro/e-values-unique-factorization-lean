import EValuesFactorization.GeometricTensorFactorial
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Normality after adding geometrically factorial coordinates over an algebraically closed field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

variable {k C : Type*} [Field k] [CommRing C] [Algebra k C]

private def evaluateRight (V : Type*) [AddCommGroup V] [Module k V] (q : C →ₗ[k] k) :
    V ⊗[k] C →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (TensorProduct.map LinearMap.id q)

@[simp] private theorem evaluateRight_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (q : C →ₗ[k] k) (v : V) (c : C) : evaluateRight V q (v ⊗ₜ[k] c) = q c • v := by
  simp [evaluateRight]

private theorem tensor_eq_zero_of_all_evaluations [IsAlgClosed k] [IsDomain C] [Algebra.FiniteType k C]
    {V : Type*} [AddCommGroup V] [Module k V] (z : V ⊗[k] C)
    (hz : ∀ q : C →ₐ[k] k, evaluateRight V q.toLinearMap z = 0) : z = 0 := by
  let bV := Basis.ofVectorSpace k V
  let bC := Basis.ofVectorSpace k C
  let left (i : Basis.ofVectorSpaceIndex k V) :=
    (TensorProduct.lid k C).toLinearMap.comp (TensorProduct.map (bV.coord i) LinearMap.id)
  have hl (i : Basis.ofVectorSpaceIndex k V) : left i z = 0 := by
    by_contra hn
    obtain ⟨q, hq⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hn
    have hmap : q.toLinearMap.comp (left i) = (bV.coord i).comp (evaluateRight V q.toLinearMap) := by
      apply TensorProduct.ext'
      intro v c
      simp [left, LinearMap.map_smul, smul_eq_mul, mul_comm]
    exact hq (by simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hz, map_zero]
      using LinearMap.congr_fun hmap z)
  apply (bV.tensorProduct bC).repr.injective
  rw [map_zero]
  ext ij
  obtain ⟨i, j⟩ := ij
  have hcoord : (Finsupp.lapply (i, j)).comp (bV.tensorProduct bC).repr.toLinearMap =
      (bC.coord j).comp (left i) := by
    apply TensorProduct.ext'
    intro v c
    simp [left, Basis.coord_apply, LinearMap.map_smul, smul_eq_mul, mul_comm]
  simpa only [LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe, hl, map_zero, Finsupp.zero_apply]
    using LinearMap.congr_fun hcoord z

private theorem tensor_mem_range_of_all_evaluations [IsAlgClosed k] [IsDomain C] [Algebra.FiniteType k C]
    {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (f : U →ₗ[k] V) (z : V ⊗[k] C)
    (hz : ∀ q : C →ₐ[k] k, evaluateRight V q.toLinearMap z ∈ LinearMap.range f) :
    z ∈ LinearMap.range (f.rTensor C) := by
  let P := LinearMap.range f
  have hp : P.mkQ.rTensor C z = 0 := by
    apply tensor_eq_zero_of_all_evaluations
    intro q
    have hmap : (evaluateRight (V ⧸ P) q.toLinearMap).comp (P.mkQ.rTensor C) =
        P.mkQ.comp (evaluateRight V q.toLinearMap) := by
      apply TensorProduct.ext'
      intro v c
      simp
    have hq : P.mkQ (evaluateRight V q.toLinearMap z) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (hz q)
    exact (LinearMap.congr_fun hmap z).trans hq
  have hker : z ∈ LinearMap.ker (P.mkQ.rTensor C) := hp
  rw [rTensor_mkQ, ← LinearMap.rTensor_range] at hker
  exact hker

private def evaluateRightAlg (A : Type*) [CommRing A] [Algebra k A] (q : C →ₐ[k] k) :
    (A ⊗[k] C) →ₐ[A] A :=
  (Algebra.TensorProduct.rid k A A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id A A) q)

@[simp] private theorem evaluateRightAlg_tmul {A : Type*} [CommRing A] [Algebra k A]
    (q : C →ₐ[k] k) (a : A) (c : C) : evaluateRightAlg A q (a ⊗ₜ[k] c) = q c • a := by
  simp [evaluateRightAlg]

private theorem evaluateRightAlg_toLinearMap {A : Type*} [CommRing A] [Algebra k A] (q : C →ₐ[k] k) :
    ((evaluateRightAlg A q).restrictScalars k).toLinearMap = evaluateRight A q.toLinearMap := by
  apply TensorProduct.ext'
  intro a c
  exact (evaluateRightAlg_tmul q a c).trans (evaluateRight_tmul q.toLinearMap a c).symm

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- A geometrically factorial algebra preserves normality when tensored with a normal algebra
over the algebraically closed coefficient field. -/
theorem GeometricallyFactorial.isIntegrallyClosed_tensor {k A C : Type u}
    [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
    [CommRing C] [Algebra k C] (hC : GeometricallyFactorial k C) : IsIntegrallyClosed (A ⊗[k] C) := by
  letI := hC.domain
  letI := hC.finiteType
  let K := FractionRing A
  let R := A ⊗[k] C
  let S := K ⊗[k] C
  let i : A →ₐ[k] K := IsScalarTower.toAlgHom k A K
  let j : R →ₐ[k] S := Algebra.TensorProduct.map i (AlgHom.id k C)
  letI : Algebra R S := j.toRingHom.toAlgebra
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat i.toLinearMap (LinearMap.id : C →ₗ[k] C)
      (IsFractionRing.injective A K) Function.injective_id
  let M := scalarDenominators (algebraMap A R)
  let X := Localization M
  letI : Algebra K X := (scalarFieldMap (algebraMap A R)).toAlgebra
  letI : IsScalarTower A K X := IsScalarTower.of_algebraMap_eq fun a =>
    (scalarFieldMap_algebraMap (algebraMap A R) a).symm
  letI : IsLocalization (Algebra.algebraMapSubmonoid R A⁰) X := inferInstanceAs (IsLocalization M X)
  letI : Algebra.IsPushout A K R X := (Algebra.isPushout_of_isLocalization A⁰ K R X).symm
  let e₀ := Algebra.IsPushout.equiv A K R X
  let e₁ := Algebra.TensorProduct.cancelBaseChange k A K K C
  let e : X ≃ₐ[R] S := by
    refine { e₀.symm.toRingEquiv.trans e₁.toRingEquiv with commutes' := fun r => ?_ }
    have hr : e₀ (1 ⊗ₜ[A] r) = algebraMap R X r := by
      rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    change e₁ (e₀.symm (algebraMap R X r)) = j r
    rw [← hr, e₀.symm_apply_apply]
    clear hr
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      change Algebra.TensorProduct.cancelBaseChange k A K K C ((1 : K) ⊗ₜ[A] (a ⊗ₜ[k] c)) = _
      rw [Algebra.TensorProduct.cancelBaseChange_tmul]
      change (a • (1 : K)) ⊗ₜ[k] c = j (a ⊗ₜ[k] c)
      rw [show j (a ⊗ₜ[k] c) = i a ⊗ₜ[k] c from Algebra.TensorProduct.map_tmul _ _ _ _,
        Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  letI : IsLocalization M S := IsLocalization.isLocalization_of_algEquiv M e
  let E := FractionRing S
  letI : Algebra R E := ((algebraMap S E).comp j.toRingHom).toAlgebra
  letI : SMul R E := (inferInstance : Algebra R E).toSMul
  letI : SMul S E := (inferInstance : Algebra S E).toSMul
  letI : IsScalarTower R S E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hM : (S⁰).comap (algebraMap R S) = R⁰ := by
    ext r
    change j r ∈ S⁰ ↔ r ∈ R⁰
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hj]
  letI : IsFractionRing R E := by
    change IsLocalization R⁰ E
    rw [← hM]
    exact IsLocalization.localization_localization_isLocalization_of_has_all_units M S⁰ E
      (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr hz.ne_zero)
  apply (isIntegrallyClosed_iff E).mpr
  intro x hx
  letI : UniqueFactorizationMonoid S := hC.factorial K
  obtain ⟨y, hy⟩ := UniqueFactorizationMonoid.integer_of_integral (A := S) (K := E) (hx.tower_top (A := S))
  have hyI : IsIntegral R y := (isIntegral_algHom_iff (IsScalarTower.toAlgHom R S E)
    (IsFractionRing.injective S E)).mp (hy.symm ▸ hx)
  have hEval (q : C →ₐ[k] k) : evaluateRight K q.toLinearMap y ∈ LinearMap.range i.toLinearMap := by
    have h : (algebraMap A K).comp (evaluateRightAlg A q).toRingHom =
        (evaluateRightAlg K q).toRingHom.comp (algebraMap R S) := by
      apply RingHom.ext
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        change algebraMap A K (evaluateRightAlg A q (a ⊗ₜ[k] c)) = evaluateRightAlg K q (j (a ⊗ₜ[k] c))
        rw [show j (a ⊗ₜ[k] c) = i a ⊗ₜ[k] c from Algebra.TensorProduct.map_tmul _ _ _ _]
        simp [j, i, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k A K]
      | add a b ha hb => simp only [map_add, ha, hb]
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (IsIntegral.map_of_comp_eq (evaluateRightAlg A q).toRingHom (evaluateRightAlg K q).toRingHom h hyI)
    refine ⟨a, ?_⟩
    rw [← evaluateRightAlg_toLinearMap q]
    exact ha
  obtain ⟨b, hb⟩ := tensor_mem_range_of_all_evaluations i.toLinearMap y hEval
  refine ⟨b, ?_⟩
  change algebraMap S E (j b) = x
  exact (congrArg (algebraMap S E) hb).trans hy

end

end EValuesFactorization
