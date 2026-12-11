import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RingHom.Finite

/-! Fraction fields of finite normal domain extensions. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

/-- An injective localization has the same fraction field as its base. -/
theorem isFractionRing_of_localization_fractionRing
    {R S L : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Field L]
    [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L] [IsFractionRing S L]
    (M : Submonoid R) [IsLocalization M S] (hM : M ≤ R⁰) : IsFractionRing R L := by
  have hInj : Function.Injective (algebraMap R S) := IsLocalization.injective S hM
  have hSub : S⁰.comap (algebraMap R S) = R⁰ := by
    ext a
    change (algebraMap R S) a ∈ S⁰ ↔ a ∈ R⁰
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hInj]
  change IsLocalization R⁰ L
  rw [← hSub]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units
    M S⁰ L (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr hz.ne_zero)

/-- The fraction field of a finite normal domain extension is finite over
the fraction field of the base. Localizing only at the nonzero elements
of the base already gives the upper fraction field. -/
theorem finite_fractionField_of_finite_normal_domain
    {R D K L : Type*} [CommRing R] [IsDomain R]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra R D] [Module.Finite R D]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra D L] [IsFractionRing D L]
    [Algebra R L] [IsScalarTower R D L] [Algebra K L] [IsScalarTower R K L] :
    Module.Finite K L := by
  letI : Algebra.IsIntegral R D := Algebra.IsIntegral.of_finite R D
  letI : IsIntegralClosure D R L := IsIntegralClosure.of_isIntegrallyClosed D R L
  letI : Algebra.IsAlgebraic D L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := D) (K := L) (C := L)).mpr inferInstance
  letI : Algebra.IsAlgebraic R L := Algebra.IsIntegral.trans_isAlgebraic R D L
  letI : Algebra.IsAlgebraic K L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := L)).mp inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid D R⁰) L :=
    IsIntegralClosure.isLocalization R K L D
  exact Module.Finite_of_isLocalization R D K L R⁰

end

end EValuesFactorization
