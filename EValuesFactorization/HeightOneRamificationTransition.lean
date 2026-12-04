import EValuesFactorization.FiniteRamificationLocus
import EValuesFactorization.NormalizationGoingDown
import EValuesFactorization.UnramifiedTensorTransition
import Mathlib.RingTheory.Flat.Stability

/-! Height-one ramification primes under flat tensor transitions. -/

namespace EValuesFactorization

open scoped TensorProduct

/-- A ramified prime of height one is recorded by its upper prime. Its
lower prime is determined by contraction. -/
def heightOneRamificationPrimes (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Set (PrimeSpectrum S) :=
  { Q | Q.asIdeal.height = 1 ∧ ¬ Algebra.IsUnramifiedAt R Q.asIdeal }

/-- The upper coordinate ring of a tensor transition is flat over the lower
coordinate ring when the transition of base rings is flat. -/
theorem flat_of_tensor_transition
    {R B D S : Type*} [CommRing R] [CommRing B] [CommRing D] [CommRing S]
    [Algebra R B] [Algebra R D] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] [Module.Flat R B]
    (e : B ⊗[R] D ≃ₐ[B] S) :
    letI : Algebra D S := ((e.toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
    Module.Flat D S := by
  let f : D →ₐ[R] S := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  letI : Algebra D S := f.toRingHom.toAlgebra
  let c := (Algebra.TensorProduct.comm R D B).trans (e.restrictScalars R)
  let eD : D ⊗[R] B ≃ₐ[D] S :=
    AlgEquiv.ofRingEquiv (f := c.toRingEquiv) (by intro d; rfl)
  exact Module.Flat.of_linearEquiv eD.symm.toLinearEquiv

/-- In a flat tensor transition, a height-one ramification prime contracts
to a height-one ramification prime if the lower generic point is unramified. -/
theorem comap_mem_heightOneRamificationPrimes_of_flat_tensor
    {R B D S : Type*} [CommRing R] [CommRing B] [CommRing D] [CommRing S]
    [IsDomain D] [Algebra R B] [Algebra R D] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] [Module.Flat R B]
    (e : B ⊗[R] D ≃ₐ[B] S)
    (hGeneric : @Algebra.IsUnramifiedAt R D _ _ _ ⊥ Ideal.bot_prime)
    {Q : PrimeSpectrum S} (hQ : Q ∈ heightOneRamificationPrimes B S) :
    PrimeSpectrum.comap ((e.toAlgHom.restrictScalars R).comp
        Algebra.TensorProduct.includeRight).toRingHom Q ∈ heightOneRamificationPrimes R D := by
  let f : D →ₐ[R] S := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  let p := PrimeSpectrum.comap f.toRingHom Q
  have hRamified : ¬ Algebra.IsUnramifiedAt R p.asIdeal := fun h =>
    hQ.2 (isUnramifiedAt_of_tensor_transition e p.asIdeal Q.asIdeal rfl h)
  letI : Algebra D S := f.toRingHom.toAlgebra
  letI : Module.Flat D S := flat_of_tensor_transition e
  have hUpper : p.asIdeal.height ≤ 1 :=
    (height_under_le_of_hasGoingDown (R := D) Q.asIdeal).trans hQ.1.le
  have hp0 : p ≠ ⊥ := by
    intro hp
    exact hRamified (hp.symm ▸ hGeneric)
  have hLower : (1 : ℕ∞) ≤ p.asIdeal.height := by
    rw [Ideal.height_eq_primeHeight]
    change (1 : ℕ∞) ≤ Order.height p
    simpa using Order.height_add_one_le (bot_lt_iff_ne_bot.mpr hp0)
  exact ⟨le_antisymm hUpper hLower, hRamified⟩

end EValuesFactorization
