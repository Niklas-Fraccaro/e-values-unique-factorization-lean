import EValuesFactorization.HeightOneRamificationLimit
import EValuesFactorization.UnramifiedTensorReflection

/-! Descent of absence of height-one ramification to a finite stage. -/

namespace EValuesFactorization

open scoped TensorProduct

universe u

/-- If the union is unramified at its height-one primes, some finite stage
has no height-one ramification primes. A flat tensor description from the
initial stage suffices to reflect the unramifiedness at a compatible limit
prime. Purity is a separate step on the finite stage. -/
theorem exists_stage_without_heightOne_ramification_of_unramified_limit
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] [Algebra R S]
    (A : ℕ → Subring R) (D : ℕ → Subring S) (hA : Monotone A) (hD : Monotone D)
    [∀ i, Algebra (A i) (D i)] [∀ i, IsNoetherianRing (D i)]
    [∀ i, Algebra.EssFiniteType (A i) (D i)]
    [∀ i, Algebra.IsIntegral (A i) (D i)] [∀ i, Algebra.HasGoingDown (A i) (D i)]
    (coverA : ∀ x : R, ∃ i, x ∈ A i) (coverD : ∀ y : S, ∃ i, y ∈ D i)
    (hScalars : ∀ (i : ℕ) (x : A i),
      (algebraMap (A i) (D i) x : S) = algebraMap R S (x : R))
    (hContract : ∀ {i j : ℕ} (hij : i ≤ j) {Q : PrimeSpectrum (D j)},
      Q ∈ heightOneRamificationPrimes (A j) (D j) →
        PrimeSpectrum.comap (Subring.inclusion (hD hij)) Q ∈
          heightOneRamificationPrimes (A i) (D i))
    (hGeneric : ∀ i, @Algebra.IsUnramifiedAt (A i) (D i) _ _ _ ⊥ Ideal.bot_prime)
    [Module.Flat (A 0) R] (e : R ⊗[A 0] D 0 ≃ₐ[R] S)
    (he : ∀ d : D 0, e (1 ⊗ₜ[A 0] d) = (d : S))
    (hUnram : ∀ Q : PrimeSpectrum S, Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) :
    ∃ i, heightOneRamificationPrimes (A i) (D i) = ∅ := by
  apply exists_stage_without_heightOne_ramification_of_no_limit_pair A D hD hContract
    hA coverA coverD hScalars hGeneric
  rintro ⟨_, Q, _, _, hHeight, hStage⟩
  let q := PrimeSpectrum.comap (D 0).subtype Q
  have hOver : q.asIdeal = Q.asIdeal.comap ((e.toAlgHom.restrictScalars (A 0)).comp
      Algebra.TensorProduct.includeRight) := by
    apply Ideal.ext
    intro d
    change (d : S) ∈ Q.asIdeal ↔ e (1 ⊗ₜ[A 0] d) ∈ Q.asIdeal
    rw [he d]
  exact (hStage 0).2
    (isUnramifiedAt_of_flat_tensor_unramified e q.asIdeal Q.asIdeal hOver (hUnram Q hHeight))

end EValuesFactorization
