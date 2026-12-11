import EValuesFactorization.HeightOneRamificationLimit
import EValuesFactorization.UnramifiedTensorReflection

/-! Descent of absence of height-one ramification to a finite stage. -/

namespace EValuesFactorization

open CategoryTheory Opposite
open scoped TensorProduct

universe u

/-- The upper contractions alone suffice for descent of height-one unramifiedness.
The base primes do not have to be part of the inverse system. -/
theorem exists_stage_without_heightOne_ramification_of_upper_limit
    {R S : Type u} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (A : ℕ → Subring R) (D : ℕ → Subring S) (hD : Monotone D)
    [∀ i, Algebra (A i) (D i)] [∀ i, IsNoetherianRing (D i)]
    [∀ i, Algebra.EssFiniteType (A i) (D i)]
    (coverD : ∀ y : S, ∃ i, y ∈ D i)
    (hContract : ∀ {i j : ℕ} (hij : i ≤ j) {Q : PrimeSpectrum (D j)},
      Q ∈ heightOneRamificationPrimes (A j) (D j) →
        PrimeSpectrum.comap (Subring.inclusion (hD hij)) Q ∈ heightOneRamificationPrimes (A i) (D i))
    (hGeneric : ∀ i, @Algebra.IsUnramifiedAt (A i) (D i) _ _ _ ⊥ Ideal.bot_prime)
    [Module.Flat (A 0) R] (e : R ⊗[A 0] D 0 ≃ₐ[R] S)
    (he : ∀ d : D 0, e (1 ⊗ₜ[A 0] d) = (d : S))
    (hUnram : ∀ Q : PrimeSpectrum S, Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) :
    ∃ i, heightOneRamificationPrimes (A i) (D i) = ∅ := by
  let F := heightOneRamificationSystem A D hD hContract
  letI (i : ℕᵒᵖ) : Finite (F.obj i) := (finite_height_one_not_isUnramifiedAt (hGeneric i.unop)).to_subtype
  have hNoSections : ¬ F.sections.Nonempty := by
    rintro ⟨s, hs⟩
    let Qs (i : ℕ) : PrimeSpectrum (D i) := (s (op i)).1
    have hRam (i : ℕ) : Qs i ∈ heightOneRamificationPrimes (A i) (D i) := (s (op i)).2
    have hComp {i j : ℕ} (hij : i ≤ j) :
        (Qs j).asIdeal.comap (Subring.inclusion (hD hij)) = (Qs i).asIdeal :=
      congrArg (fun q => q.1.asIdeal) (hs (homOfLE hij).op)
    obtain ⟨q, hq, hHeight, hqComp⟩ := exists_limit_height_one_prime_of_compatible_stages D hD coverD
      (fun i => (Qs i).asIdeal) (fun i => (Qs i).isPrime) (fun i => (hRam i).1) hComp
    letI : q.IsPrime := hq
    have hOver : (Qs 0).asIdeal = q.comap ((e.toAlgHom.restrictScalars (A 0)).comp
        Algebra.TensorProduct.includeRight) := by
      rw [← hqComp 0]
      apply Ideal.ext
      intro d
      change (d : S) ∈ q ↔ e (1 ⊗ₜ[A 0] d) ∈ q
      rw [he d]
    exact (hRam 0).2
      (isUnramifiedAt_of_flat_tensor_unramified e (Qs 0).asIdeal q hOver (hUnram ⟨q, hq⟩ hHeight))
  obtain ⟨i, hi⟩ := exists_empty_stage_of_no_compatible_pair F hNoSections
  exact ⟨i, Set.eq_empty_iff_forall_not_mem.mpr fun Q hQ => hi.false ⟨Q, hQ⟩⟩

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
