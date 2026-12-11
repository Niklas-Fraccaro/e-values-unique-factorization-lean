import EValuesFactorization.AffineLineUnramifiedCompositum
import EValuesFactorization.GenericFiberNormalization
import EValuesFactorization.LaurentScalarExtension
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Fraction models with the same coordinate on the affine and Laurent lines. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped nonZeroDivisors TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- Inverting the nonzero coefficients of a Laurent ring gives the
Laurent ring over the coefficient fraction field. -/
theorem laurentCoefficient_isLocalization
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    letI : Algebra (LaurentPolynomial R) (LaurentPolynomial K) := WideE.laurentCoefficientAlgebra R K
    IsLocalization (Algebra.algebraMapSubmonoid (LaurentPolynomial R) R⁰) (LaurentPolynomial K) := by
  let A := LaurentPolynomial R
  letI : Algebra A (LaurentPolynomial K) := WideE.laurentCoefficientAlgebra R K
  letI : Algebra A (K ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A R⁰) (K ⊗[R] A) :=
    baseChange_isLocalization R⁰
  exact IsLocalization.isLocalization_of_algEquiv (Algebra.algebraMapSubmonoid A R⁰)
    (laurentScalarExtension (k := R) (E := K))

/-- Extending the coefficients to their fraction field before taking
Laurent fractions preserves the fraction field of the Laurent ring. -/
theorem isFractionRing_laurent_of_coefficient_fractionRing
    {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K]
    [Algebra (LaurentPolynomial K) L] [IsFractionRing (LaurentPolynomial K) L] :
    let A := LaurentPolynomial R
    let P := LaurentPolynomial K
    letI : Algebra A P := WideE.laurentCoefficientAlgebra R K
    letI : Algebra A L := ((algebraMap P L).comp (algebraMap A P)).toAlgebra
    IsFractionRing A L := by
  let A := LaurentPolynomial R
  let P := LaurentPolynomial K
  letI : Algebra A P := WideE.laurentCoefficientAlgebra R K
  letI : Algebra A L := ((algebraMap P L).comp (algebraMap A P)).toAlgebra
  letI : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := Algebra.algebraMapSubmonoid A R⁰
  letI : IsLocalization M P := laurentCoefficient_isLocalization
  have hC : Function.Injective (algebraMap R A) := by
    intro a b hab
    apply Polynomial.C_injective
    apply Polynomial.toLaurent_injective
    simpa only [Polynomial.toLaurent_C] using hab
  have hM : M ≤ A⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact (map_ne_zero_iff _ hC).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha)
  have hf : Function.Injective (algebraMap A P) := IsLocalization.injective P hM
  have hSub : P⁰.comap (algebraMap A P) = A⁰ := by
    ext p
    change (algebraMap A P) p ∈ P⁰ ↔ p ∈ A⁰
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hf]
  change IsLocalization A⁰ L
  rw [← hSub]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units
    M P⁰ L (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr hz.ne_zero)

/-- Inverting the variable preserves the fraction field of the polynomial ring. -/
theorem isFractionRing_polynomial_of_laurent_fractionRing
    {R L : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra (LaurentPolynomial R) L] [IsFractionRing (LaurentPolynomial R) L] :
    letI : Algebra R[X] L :=
      ((algebraMap (LaurentPolynomial R) L).comp (algebraMap R[X] (LaurentPolynomial R))).toAlgebra
    IsFractionRing R[X] L := by
  let A := LaurentPolynomial R
  letI : Algebra R[X] L := ((algebraMap A L).comp (algebraMap R[X] A)).toAlgebra
  letI : IsScalarTower R[X] A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hSub : A⁰.comap (algebraMap R[X] A) = R[X]⁰ := by
    ext p
    change p.toLaurent ∈ A⁰ ↔ p ∈ R[X]⁰
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, Polynomial.toLaurent_ne_zero]
  change IsLocalization R[X]⁰ L
  rw [← hSub]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units
    (Submonoid.powers (X : R[X])) A⁰ L (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr hz.ne_zero)

set_option maxHeartbeats 1400000 in
/-- The original Laurent coordinate presents a scalar compositum as
the fraction field of the Laurent polynomial ring over its enlarged scalars. -/
theorem isFractionRing_laurentLine_of_scalarCompositum
    {K F L : Type} [Field K] [Field F] [Field L]
    [Algebra (LaurentPolynomial K) F] [IsFractionRing (LaurentPolynomial K) F]
    [Algebra F L] [Algebra (LaurentPolynomial K) L] [IsScalarTower (LaurentPolynomial K) F L]
    [Algebra K L] [IsScalarTower K (LaurentPolynomial K) L]
    (C : IntermediateField K L) [FiniteDimensional K C]
    (hC : IntermediateField.adjoin F (C : Set L) = ⊤) :
    let x := Units.map (algebraMap (LaurentPolynomial K) L).toMonoidHom
      (LaurentPolynomial.isUnit_T (R := K) 1).unit
    letI : Algebra (LaurentPolynomial C) L := (LaurentPolynomial.eval₂ (algebraMap C L) x).toAlgebra
    IsFractionRing (LaurentPolynomial C) L := by
  let A := LaurentPolynomial K
  let x := Units.map (algebraMap A L).toMonoidHom (LaurentPolynomial.isUnit_T (R := K) 1).unit
  letI : Algebra (LaurentPolynomial C) L := (LaurentPolynomial.eval₂ (algebraMap C L) x).toAlgebra
  letI : Algebra K[X] F := ((algebraMap A F).comp (algebraMap K[X] A)).toAlgebra
  letI : Algebra K[X] L := ((algebraMap A L).comp (algebraMap K[X] A)).toAlgebra
  letI : IsFractionRing K[X] F := isFractionRing_polynomial_of_laurent_fractionRing
  letI : IsScalarTower K[X] F L := IsScalarTower.of_algebraMap_eq fun p =>
    IsScalarTower.algebraMap_apply A F L (algebraMap K[X] A p)
  letI : IsScalarTower K K[X] L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap K L a = (algebraMap A L) ((Polynomial.C a).toLaurent)
    rw [Polynomial.toLaurent_C]
    exact IsScalarTower.algebraMap_apply K A L a
  have hx : (x : L) = algebraMap K[X] L X := by
    change (algebraMap A L) ((LaurentPolynomial.isUnit_T (R := K) 1).unit : A) =
      (algebraMap A L) ((X : K[X]).toLaurent)
    rw [IsUnit.unit_spec, Polynomial.toLaurent_X]
  letI : Algebra C[X] L := (aeval (algebraMap K[X] L X)).toRingHom.toAlgebra
  letI : IsFractionRing C[X] L := isFractionRing_affineLine_of_scalarCompositum C hC
  letI : IsScalarTower C[X] (LaurentPolynomial C) L := IsScalarTower.of_algebraMap_eq fun p => by
    change aeval (algebraMap K[X] L X) p = LaurentPolynomial.eval₂ (algebraMap C L) x p.toLaurent
    rw [LaurentPolynomial.eval₂_toLaurent, ← hx]
    rfl
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (Submonoid.powers (X : C[X])) (LaurentPolynomial C) L

end

end EValuesFactorization
