import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Locus

/-! Finiteness of the codimension-one ramification locus at Noetherian stages. -/

namespace EValuesFactorization

universe u

open scoped nonZeroDivisors

/-- In a Noetherian domain, only finitely many height-one primes lie in the
complement of an open unramified locus containing the generic point. -/
theorem finite_height_one_not_isUnramifiedAt {R S : Type u} [CommRing R] [CommRing S]
    [IsDomain S] [IsNoetherianRing S] [Algebra R S] [Algebra.EssFiniteType R S]
    (hGeneric : @Algebra.IsUnramifiedAt R S _ _ _ ⊥ Ideal.bot_prime) :
    {q : PrimeSpectrum S | q.asIdeal.height = 1 ∧ ¬ Algebra.IsUnramifiedAt R q.asIdeal}.Finite := by
  classical
  have hClosed : IsClosed (Algebra.unramifiedLocus R S)ᶜ :=
    (Algebra.isOpen_unramifiedLocus (R := R) (A := S)).isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hClosed
  have hI0 : I ≠ ⊥ := by
    intro hbot
    have hMem : (⊥ : PrimeSpectrum S) ∈ (Algebra.unramifiedLocus R S)ᶜ := by
      rw [hI, hbot, PrimeSpectrum.zeroLocus_bot]
      exact Set.mem_univ _
    exact hMem hGeneric
  have hInj : Function.Injective (PrimeSpectrum.asIdeal (R := S)) := @PrimeSpectrum.ext _ _
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing S I).preimage hInj.injOn).subset ?_
  rintro q ⟨hq, hUnram⟩
  have hIq : I ≤ q.asIdeal := by
    have hMem : q ∈ (Algebra.unramifiedLocus R S)ᶜ := hUnram
    rw [hI] at hMem
    exact hMem
  change q.asIdeal ∈ I.minimalPrimes
  refine ⟨⟨q.isPrime, hIq⟩, ?_⟩
  rintro J ⟨hJ, hIJ⟩ hJq
  let j : PrimeSpectrum S := ⟨J, hJ⟩
  have hj0 : (⊥ : PrimeSpectrum S) < j := bot_lt_iff_ne_bot.mpr fun h => by
    have hJ0 : J = (⊥ : Ideal S) := congrArg PrimeSpectrum.asIdeal h
    rw [hJ0] at hIJ
    exact hI0 (le_antisymm hIJ bot_le)
  have hHeight : Order.height q = 1 := by
    rw [Ideal.height_eq_primeHeight] at hq
    exact hq
  by_contra hqJ
  have hjq : j < q := lt_of_le_of_ne hJq fun h =>
    hqJ (le_of_eq (congrArg PrimeSpectrum.asIdeal h).symm)
  have h1 : (1 : ℕ∞) ≤ Order.height j := by simpa using Order.height_add_one_le hj0
  have h2 := (add_le_add_right h1 1).trans (Order.height_add_one_le hjq)
  rw [hHeight] at h2
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) h2

/-- The generic point of the integral closure in a finite separable field
extension is unramified since its local ring is the extension field. -/
theorem normalization_isUnramifiedAt_generic {R K L : Type*}
    [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    @Algebra.IsUnramifiedAt R (integralClosure R L) _ _ _ ⊥ Ideal.bot_prime := by
  let C := integralClosure R L
  let p : Ideal C := ⊥
  letI : p.IsPrime := Ideal.bot_prime
  letI : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension K L
  have hM : p.primeCompl = C⁰ := by
    ext x
    exact mem_nonZeroDivisors_iff_ne_zero.symm
  letI : IsLocalization p.primeCompl L := hM ▸ (inferInstance : IsFractionRing C L)
  letI : Algebra.FormallyUnramified R K := Algebra.FormallyUnramified.of_isLocalization R⁰
  letI : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hL : Algebra.FormallyUnramified R L := Algebra.FormallyUnramified.comp R K L
  let e := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) L).restrictScalars R
  exact (Algebra.FormallyUnramified.iff_of_equiv e).mpr hL

/-- The height-one ramification pairs in a finite separable normalization
form a finite set. Each lower prime is the contraction of the recorded upper prime. -/
theorem normalization_finite_height_one_not_isUnramifiedAt {R L : Type u} {K : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    {q : PrimeSpectrum (integralClosure R L) |
      q.asIdeal.height = 1 ∧ ¬ Algebra.IsUnramifiedAt R q.asIdeal}.Finite := by
  letI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L _
  letI : IsNoetherianRing (integralClosure R L) := isNoetherian_of_tower R inferInstance
  exact finite_height_one_not_isUnramifiedAt (normalization_isUnramifiedAt_generic (K := K))

end EValuesFactorization
