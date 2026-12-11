import EValuesFactorization.HeightOneRamificationDescent
import Mathlib.RingTheory.Etale.Basic

/-! The finite normalization and codimension-one étale criterion for a tensor tower. -/

namespace EValuesFactorization

/-- A nonzero element of a factorial ring is a unit if it avoids all height-one
primes. This applies to the discriminant of a finite free normalization. -/
theorem isUnit_of_avoids_heightOnePrimes {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (a : R) (ha : a ≠ 0)
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → a ∉ P) : IsUnit a := by
  by_contra hn
  obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hn ha
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let P : Ideal R := Ideal.span {p}
  letI : P.IsPrime := (Ideal.span_singleton_prime hp'.ne_zero).mpr hp'
  exact h P (height_span_singleton_of_prime hp') (Ideal.mem_span_singleton.mpr hpa)

open scoped TensorProduct

universe u

/-- Purity in the form needed at a finite normalization stage. -/
def FiniteStageHeightOnePurity (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  heightOneRamificationPrimes R S = ∅ → Algebra.Etale R S

/-- An étale algebra is unramified at every prime of its spectrum. -/
theorem isUnramifiedAt_of_etale {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (Q : Ideal S) [Q.IsPrime] : Algebra.IsUnramifiedAt R Q := by
  letI : Algebra.FormallyUnramified S (Localization.AtPrime Q) :=
    Algebra.FormallyUnramified.of_isLocalization Q.primeCompl
  exact Algebra.FormallyUnramified.comp R S (Localization.AtPrime Q)

/-- A normalization described by a tower of finite-stage tensor models is
finite and finitely presented. If purity holds at each finite stage, the
normalization is étale exactly when it is unramified at every height-one
prime. The limit base may be non-Noetherian. -/
theorem normalization_finite_finitelyPresented_etale_iff_heightOne
    {R L : Type u} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    (A : ℕ → Subring R) (D : ℕ → Subring (integralClosure R L))
    (hA : Monotone A) (hD : Monotone D)
    [∀ i, Algebra (A i) (D i)] [∀ i, IsNoetherianRing (D i)]
    [IsNoetherianRing (A 0)] [Module.Finite (A 0) (D 0)]
    [∀ i, Algebra.EssFiniteType (A i) (D i)]
    [∀ i, Algebra.IsIntegral (A i) (D i)] [∀ i, Algebra.HasGoingDown (A i) (D i)]
    (coverA : ∀ x : R, ∃ i, x ∈ A i) (coverD : ∀ y : integralClosure R L, ∃ i, y ∈ D i)
    (hScalars : ∀ (i : ℕ) (x : A i),
      (algebraMap (A i) (D i) x : integralClosure R L) =
        algebraMap R (integralClosure R L) (x : R))
    (hContract : ∀ {i j : ℕ} (hij : i ≤ j) {Q : PrimeSpectrum (D j)},
      Q ∈ heightOneRamificationPrimes (A j) (D j) →
        PrimeSpectrum.comap (Subring.inclusion (hD hij)) Q ∈
          heightOneRamificationPrimes (A i) (D i))
    (hGeneric : ∀ i, @Algebra.IsUnramifiedAt (A i) (D i) _ _ _ ⊥ Ideal.bot_prime)
    [Module.Flat (A 0) R]
    (e : ∀ i, R ⊗[A i] D i ≃ₐ[R] integralClosure R L)
    (he : ∀ d : D 0, e 0 (1 ⊗ₜ[A 0] d) = (d : integralClosure R L))
    (hPurity : ∀ i, FiniteStageHeightOnePurity (A i) (D i)) :
    Module.Finite R (integralClosure R L) ∧ Algebra.FinitePresentation R (integralClosure R L) ∧
      (Algebra.Etale R (integralClosure R L) ↔
        ∀ Q : PrimeSpectrum (integralClosure R L),
          Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) := by
  letI : Algebra.FinitePresentation (A 0) (D 0) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Module.Finite.of_surjective (e 0).toLinearMap (e 0).surjective,
    Algebra.FinitePresentation.equiv (e 0), ?_⟩
  constructor
  · intro hEtale Q _
    exact isUnramifiedAt_of_etale Q.asIdeal
  · intro hUnram
    obtain ⟨i, hi⟩ := exists_stage_without_heightOne_ramification_of_unramified_limit
      A D hA hD coverA coverD hScalars hContract hGeneric (e 0) he hUnram
    letI : Algebra.Etale (A i) (D i) := hPurity i hi
    exact Algebra.Etale.of_equiv (e i)

end EValuesFactorization
