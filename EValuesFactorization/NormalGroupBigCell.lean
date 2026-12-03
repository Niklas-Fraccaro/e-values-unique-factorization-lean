import EValuesFactorization.BigCellTranslationCover
import EValuesFactorization.NormalPrincipalOpenCover
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! A factorial identity chart gives normality of the affine group and finiteness of its normalization cover. -/

noncomputable section

namespace EValuesFactorization

open WideE

variable {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

omit [CharZero k] in
/-- The translates of a factorial chart around the identity give normality
of the entire affine group. -/
theorem isIntegrallyClosed_of_factorialGroupChart (d : H)
    (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (hChart : [IsDomain (Localization.Away d)] → UniqueFactorizationMonoid (Localization.Away d)) :
    IsIntegrallyClosed H := by
  have hd₀ : d ≠ 0 := by
    intro h
    exact hd (by rw [h, map_zero])
  letI : IsDomain (Localization.Away d) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors H (powers_le_nonZeroDivisors_of_noZeroDivisors hd₀)
  letI : UniqueFactorizationMonoid (Localization.Away d) := hChart
  apply isIntegrallyClosed_of_normal_principalOpens _ (span_hopfTranslation_eq_top d hd)
  rintro _ ⟨p, rfl⟩
  let e := IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers d)
    (T := Submonoid.powers (hopfTranslation p d)) (Localization.Away d)
    (Localization.Away (hopfTranslation p d)) (hopfTranslation p) (by rw [Submonoid.map_powers])
  letI : IsDomain (Localization.Away (hopfTranslation p d)) :=
    MulEquiv.isDomain _ e.symm.toMulEquiv
  letI : UniqueFactorizationMonoid (Localization.Away (hopfTranslation p d)) :=
    MulEquiv.uniqueFactorizationMonoid (α := Localization.Away d)
      (β := Localization.Away (hopfTranslation p d)) e.toMulEquiv inferInstance
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

/-- Normalization in a finite extension of the group's function field is
finite for a group with the indicated factorial identity chart. -/
theorem finite_normalization_of_factorialGroupChart {K L : Type*} [Field K] [Field L]
    [Algebra H K] [IsFractionRing H K] [Algebra H L] [Algebra K L] [IsScalarTower H K L]
    [FiniteDimensional K L] (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (hChart : [IsDomain (Localization.Away d)] → UniqueFactorizationMonoid (Localization.Away d)) :
    Module.Finite H (integralClosure H L) := by
  letI : IsIntegrallyClosed H := isIntegrallyClosed_of_factorialGroupChart d hd hChart
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : CharZero H := charZero_of_injective_algebraMap (algebraMap k H).injective
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective H K)
  exact IsIntegralClosure.finite H K L (integralClosure H L)

end EValuesFactorization
