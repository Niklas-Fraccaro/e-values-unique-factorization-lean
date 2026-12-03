import EValuesFactorization.BigCellBaseChange
import EValuesFactorization.NormalBoundaryPrimes
import WideE.HopfSmoothLocus
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Large cells and their codimension-one boundary give factoriality for affine groups. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct nonZeroDivisors

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

universe u

theorem away_isDomain {A : Type*} [CommRing A] [IsDomain A]
    {a : A} (ha : a ≠ 0) : IsDomain (Localization.Away a) := by
  have hPowers : Submonoid.powers a ≤ A⁰ := by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ ha)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (S := Localization.Away a) A hPowers

set_option maxHeartbeats 1000000 in
/-- One factorial principal open makes an integral affine group normal:
translations of that open meet every closed point. -/
theorem isIntegrallyClosed_of_factorial_principalOpen
    (k : Type u) [Field k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {d : H} (hd : d ≠ 0)
    (hFactorial : letI : IsDomain (Localization.Away d) := away_isDomain hd
      UniqueFactorizationMonoid (Localization.Away d)) : IsIntegrallyClosed H := by
  let S := Localization.Away d
  letI : IsDomain S := away_isDomain hd
  letI : UniqueFactorizationMonoid S := hFactorial
  obtain ⟨q, hq⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hd
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  letI : P.IsMaximal := hP
  let p := maximalIdealPoint (k := k) P
  let τ := (hopfTranslation q).trans (hopfTranslation p).symm
  let Q := P.comap τ.toRingEquiv.toRingHom
  letI : Q.IsPrime := Ideal.IsPrime.comap _
  have hdQ : d ∈ Q.primeCompl := by
    change τ d ∉ P
    intro hm
    have he : p (τ d) = q d := by
      rw [← hopfTranslation_counit p]
      change Bialgebra.counitAlgHom k H
        (hopfTranslation p ((hopfTranslation p).symm (hopfTranslation q d))) = q d
      rw [AlgEquiv.apply_symm_apply, hopfTranslation_counit]
    have hzero : p (τ d) = 0 := by
      rw [← maximalIdealPoint_ker (k := k) P] at hm
      exact hm
    exact hq (he.symm.trans hzero)
  have hLe : Submonoid.powers d ≤ Q.primeCompl := by
    rintro a ⟨n, rfl⟩
    exact Q.primeCompl.pow_mem hdQ n
  let T := Localization.AtPrime Q
  letI : Algebra S T := IsLocalization.localizationAlgebraOfSubmonoidLe S T
    (Submonoid.powers d) Q.primeCompl hLe
  letI : IsScalarTower H S T := IsLocalization.localization_isScalarTower_of_submonoid_le S T
    (Submonoid.powers d) Q.primeCompl hLe
  let N := Q.primeCompl.map (algebraMap H S)
  letI : IsLocalization N T :=
    IsLocalization.isLocalization_of_submonoid_le S T (Submonoid.powers d) Q.primeCompl hLe
  have hT : UniqueFactorizationMonoid T := uniqueFactorizationMonoid_of_isLocalization N
  have hMap : Q.primeCompl.map τ.toRingEquiv.toRingHom = P.primeCompl := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro ha
      refine ⟨τ.symm a, ?_, τ.apply_symm_apply a⟩
      change τ (τ.symm a) ∉ P
      rwa [τ.apply_symm_apply]
  let e := IsLocalization.algEquivOfAlgEquiv T (Localization.AtPrime P) τ hMap
  letI : UniqueFactorizationMonoid (Localization.AtPrime P) := e.toMulEquiv.uniqueFactorizationMonoid hT
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {k H : Type u} [Field k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1000000 in
/-- A commutative affine group algebra with a polynomial big cell is
geometrically factorial when its boundary equations have order one along
their single supported prime divisors. -/
theorem uniqueFactorizationMonoid_tensor_of_discreteValuationBigCell
    {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Algebra k R]
    (boundary : Multiset H)
    (hBoundary : ∀ b ∈ boundary, b ≠ 0 ∧
      ∃ (P : Ideal H) (hP : P.IsPrime), letI : P.IsPrime := hP
        Ideal.span ({algebraMap H (Localization.AtPrime P) b} :
          Set (Localization.AtPrime P)) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
          ∀ (Q : Ideal H) [Q.IsPrime],
            IsDiscreteValuationRing (Localization.AtPrime Q) → Q ≠ P → b ∉ Q)
    {ι : Type u} (d : MvPolynomial ι k) (hd : d ≠ 0)
    (chart : Localization.Away boundary.prod ≃ₐ[k] Localization.Away d) :
    UniqueFactorizationMonoid (R ⊗[k] H) := by
  have hProd : boundary.prod ≠ 0 := Multiset.prod_ne_zero fun ht => (hBoundary 0 ht).1 rfl
  letI : IsDomain (Localization.Away d) := away_isDomain hd
  letI : IsDomain (Localization.Away boundary.prod) := away_isDomain hProd
  have hChart : UniqueFactorizationMonoid (Localization.Away d) :=
    uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers d)
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  letI : IsIntegrallyClosed H := isIntegrallyClosed_of_factorial_principalOpen k hProd
    (chart.symm.toMulEquiv.uniqueFactorizationMonoid hChart)
  refine uniqueFactorizationMonoid_tensor_of_bigCell boundary ?_ d hd chart
  intro b hb
  obtain ⟨hne, P, hP, hOrder, hSupport⟩ := hBoundary b hb
  letI : P.IsPrime := hP
  exact prime_of_single_discreteValuationBoundary hne P hOrder hSupport

end

end EValuesFactorization
