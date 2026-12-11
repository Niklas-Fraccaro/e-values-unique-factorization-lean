import EValuesFactorization.AffineLineUnramifiedCompositum
import EValuesFactorization.FiniteNormalDomainFractionModel
import EValuesFactorization.LocalizationRamification
import EValuesFactorization.PolynomialGaussUnramified

/-! Purity for affine-line normalization from purity in the coefficients. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Purity in the coefficient ring implies the height-one criterion for
finite normalizations over its affine line. -/
theorem finiteEtale_affineLineNormalization_of_purity_coefficients
    {R L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [Countable (FractionRing R)] [Field L]
    (hPurity : HeightOnePurityForFiniteNormalDomains R) :
    let K := FractionRing R
    let A := R[X]
    let P := K[X]
    let F := FractionRing P
    ∀ [Algebra F L] [FiniteDimensional F L],
      letI : Algebra A P := (Polynomial.mapRingHom (algebraMap R K)).toAlgebra
      letI : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
      letI : Algebra A L := ((algebraMap P L).comp (algebraMap A P)).toAlgebra
      heightOneRamificationPrimes A (integralClosure A L) = ∅ →
        Algebra.Etale A (integralClosure A L) := by
  let K := FractionRing R
  let A := R[X]
  let P := K[X]
  let F := FractionRing P
  dsimp only
  intro _ _
  letI : Algebra A P := (Polynomial.mapRingHom (algebraMap R K)).toAlgebra
  letI : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
  letI : Algebra A F := ((algebraMap P F).comp (algebraMap A P)).toAlgebra
  letI : Algebra A L := ((algebraMap P L).comp (algebraMap A P)).toAlgebra
  letI : Algebra K L := ((algebraMap P L).comp (algebraMap K P)).toAlgebra
  letI : IsScalarTower P F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing A F := isFractionRing_polynomial_of_coefficient_fractionRing (K := K)
  letI : IsNoetherianRing A := Polynomial.isNoetherianRing
  letI : IsIntegrallyClosed A := isIntegrallyClosed_polynomial_of_infinite_field (k := ℚ)
  letI : CharZero K := charZero_of_injective_ringHom
    ((algebraMap R K).comp (algebraMap ℚ R)).injective
  letI : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral _ _
  let D := integralClosure A L
  letI : Module.Finite A D := IsIntegralClosure.finite A F L D
  let M := R⁰.map (Polynomial.C : R →+* A)
  letI : IsLocalization M P := polynomial_isLocalization_constants
  intro h
  have hGeneric : heightOneRamificationPrimes P (integralClosure P L) = ∅ :=
    heightOneRamificationPrimes_eq_empty_of_equiv (localizedNormalizationEquiv (D := D) M)
      (heightOneRamificationPrimes_eq_empty_of_localization M h)
  obtain ⟨C', hFinite, hTop⟩ :=
    exists_affineLine_scalarCompositum_of_heightOneUnramified (F := F) hGeneric
  letI : FiniteDimensional K C' := hFinite
  letI : Algebra R C' := ((algebraMap K C').comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K C' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let N := integralClosure R C'
  letI : Algebra ℚ N := ((algebraMap R N).comp (algebraMap ℚ R)).toAlgebra
  letI : IsScalarTower R N C' := inferInstance
  letI : Module.Finite R N := IsIntegralClosure.finite R K C' N
  letI : IsNoetherianRing N := IsNoetherianRing.of_finite R N
  letI : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension K
  letI : Algebra.IsIntegral R N := Algebra.IsIntegral.of_finite R N
  letI : Algebra.HasGoingDown R N := normalization_hasGoingDown (K := K)
  letI : IsFractionRing N C' := integralClosure.isFractionRing_of_finite_extension K C'
  let x := algebraMap P L X
  letI : Algebra C'[X] L := (aeval x).toRingHom.toAlgebra
  letI : IsFractionRing C'[X] L := isFractionRing_affineLine_of_scalarCompositum C' hTop
  letI : Algebra N[X] C'[X] := (Polynomial.mapRingHom (algebraMap N C')).toAlgebra
  letI : Algebra N[X] L := ((algebraMap C'[X] L).comp (algebraMap N[X] C'[X])).toAlgebra
  letI : IsFractionRing N[X] L := isFractionRing_polynomial_of_coefficient_fractionRing (K := C')
  letI : IsIntegrallyClosed N[X] := isIntegrallyClosed_polynomial_of_infinite_field (k := ℚ)
  letI : Algebra A N[X] := (Polynomial.mapRingHom (algebraMap R N)).toAlgebra
  have hMap : (algebraMap N[X] L).comp (algebraMap A N[X]) = algebraMap A L := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval x (((Polynomial.C a).map (algebraMap R N)).map (algebraMap N C')) =
        algebraMap P L ((Polynomial.C a).map (algebraMap R K))
      rw [Polynomial.map_C, Polynomial.map_C, Polynomial.aeval_C, Polynomial.map_C]
      change algebraMap C' L (algebraMap N C' (algebraMap R N a)) =
        algebraMap K L (algebraMap R K a)
      rw [← IsScalarTower.algebraMap_apply R N C']
      exact (IsScalarTower.algebraMap_apply K C' L (algebraMap R K a)).symm
    · change aeval x (((X : R[X]).map (algebraMap R N)).map (algebraMap N C')) =
        algebraMap P L ((X : R[X]).map (algebraMap R K))
      simp only [Polynomial.map_X, Polynomial.aeval_X, x]
  letI : IsScalarTower A N[X] L := IsScalarTower.of_algebraMap_eq fun a =>
    (RingHom.congr_fun hMap a).symm
  have hAlgebra : ((algebraMap N[X] L).comp (algebraMap A N[X])).toAlgebra =
      (inferInstance : Algebra A L) := Algebra.algebra_ext _ _ (RingHom.congr_fun hMap)
  letI : IsIntegralClosure N[X] A L := by
    have hModel := isIntegralClosure_polynomial_of_integralCoefficients (R := R) (S := N) (L := L)
    exact Eq.mp (congrArg (fun a : Algebra A L => letI := a; IsIntegralClosure N[X] A L) hAlgebra) hModel
  let e : N[X] ≃ₐ[A] D := IsIntegralClosure.equiv A N[X] L D
  have hN := heightOneRamificationPrimes_eq_empty_of_equiv e.symm h
  letI : Algebra.Etale A N[X] := etale_polynomial_of_heightOneUnramified_of_purity_coefficients
    (normalization_algebraMap_injective (K := K)) hPurity hN
  exact Algebra.Etale.of_equiv e

set_option maxHeartbeats 1650000 in
/-- Purity for finite normal domain extensions is preserved by adding a
polynomial variable to a normal noetherian ℚ-algebra with countable fraction field. -/
theorem HeightOnePurityForFiniteNormalDomains.polynomial
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Algebra ℚ R] [Countable (FractionRing R)] (hPurity : HeightOnePurityForFiniteNormalDomains R) :
    HeightOnePurityForFiniteNormalDomains R[X] := by
  intro D _ _ _ _ _ hInj hUn
  let A := R[X]
  let P := (FractionRing R)[X]
  let F := FractionRing P
  let L := FractionRing D
  letI : Algebra A P := (Polynomial.mapRingHom (algebraMap R (FractionRing R))).toAlgebra
  letI : Algebra A F := ((algebraMap P F).comp (algebraMap A P)).toAlgebra
  letI : IsFractionRing A F := isFractionRing_polynomial_of_coefficient_fractionRing (K := FractionRing R)
  letI : Algebra A L := ((algebraMap D L).comp (algebraMap A D)).toAlgebra
  letI : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAL : Function.Injective (algebraMap A L) := (IsFractionRing.injective D L).comp hInj
  let f : F →+* L := IsFractionRing.lift hAL
  letI : Algebra F L := f.toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hAL a).symm
  letI : Module.Finite F L := finite_fractionField_of_finite_normal_domain (R := A) (D := D)
  let aP : Algebra P L := ((algebraMap F L).comp (algebraMap P F)).toAlgebra
  have hAlgebra : (aP.algebraMap.comp (algebraMap A P)).toAlgebra = (inferInstance : Algebra A L) := by
    apply Algebra.algebra_ext
    intro a
    change (algebraMap F L) (algebraMap A F a) = algebraMap A L a
    exact (IsScalarTower.algebraMap_apply A F L a).symm
  let criterion (a : Algebra A L) : Prop :=
    letI := a
    heightOneRamificationPrimes A (integralClosure A L) = ∅ →
      Algebra.Etale A (integralClosure A L)
  have hc : criterion (aP.algebraMap.comp (algebraMap A P)).toAlgebra :=
    finiteEtale_affineLineNormalization_of_purity_coefficients (L := L) hPurity
  have hCriterion : criterion (inferInstance : Algebra A L) := Eq.mp (congrArg criterion hAlgebra) hc
  letI : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  letI : IsIntegralClosure D A L := IsIntegralClosure.of_isIntegrallyClosed D A L
  let e := IsIntegralClosure.equiv A D L (integralClosure A L)
  letI : Algebra.Etale A (integralClosure A L) :=
    hCriterion (heightOneRamificationPrimes_eq_empty_of_equiv e hUn)
  exact Algebra.Etale.of_equiv e.symm

end

end EValuesFactorization
