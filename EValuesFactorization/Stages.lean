import Mathlib.Algebra.Ring.Regular
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! The directed-union arguments used for the localized ring and its scalar coefficients. -/

namespace EValuesFactorization

variable {R I : Type*} [CommRing R] [IsDomain R]

/-- Localized prime factorizations persist along a union of stages when stage primes
remain prime in the union. -/
theorem uniqueFactorizationMonoid_of_primeStages (A : I → Subring R)
    (cover : ∀ x : R, ∃ i, x ∈ A i)
    (factorial : ∀ i, UniqueFactorizationMonoid (A i))
    (prime_image : ∀ (i) (x : A i), Prime x → Prime (x : R)) :
    UniqueFactorizationMonoid R := by
  refine UniqueFactorizationMonoid.iff_exists_prime_factors.mpr ?_
  intro x hx
  obtain ⟨i, hi⟩ := cover x
  letI := factorial i
  let a : A i := ⟨x, hi⟩
  have ha : a ≠ 0 := fun h => hx (congrArg Subtype.val h)
  obtain ⟨s, hs, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
  refine ⟨s.map (A i).subtype, ?_, ?_⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hy
    exact prime_image i p (hs p hp)
  · rw [← map_multiset_prod]
    exact hprod.map (A i).subtype

/-- A factorization test can be made on a common factorial stage when the stage
inclusions reflect units, even if a prime can split on a later stage. -/
theorem prime_of_irreducible_of_factorialStages (A : I → Subring R)
    (cover : ∀ s : Finset R, ∃ i, ∀ x ∈ s, x ∈ A i)
    (factorial : ∀ i, UniqueFactorizationMonoid (A i))
    (unit_reflects : ∀ (i) (x : A i), IsUnit (x : R) → IsUnit x)
    {x : R} (hx : Irreducible x) : Prime x := by
  classical
  refine ⟨hx.ne_zero, hx.not_isUnit, ?_⟩
  intro a b h
  obtain ⟨c, hc⟩ := h
  obtain ⟨i, hi⟩ := cover {x, a, b, c}
  let p : A i := ⟨x, hi x (by simp)⟩
  let r : A i := ⟨a, hi a (by simp)⟩
  let s : A i := ⟨b, hi b (by simp)⟩
  let t : A i := ⟨c, hi c (by simp)⟩
  have hp : Irreducible p := by
    refine ⟨fun h => hx.not_isUnit (h.map (A i).subtype), ?_⟩
    intro y z hyz
    exact (hx.isUnit_or_isUnit (congrArg Subtype.val hyz)).imp
      (unit_reflects i y) (unit_reflects i z)
  letI := factorial i
  have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hd : p ∣ r * s := ⟨t, Subtype.ext hc⟩
  exact (hp'.dvd_mul.mp hd).imp
    (fun h => map_dvd (A i).subtype h) (fun h => map_dvd (A i).subtype h)

end EValuesFactorization
