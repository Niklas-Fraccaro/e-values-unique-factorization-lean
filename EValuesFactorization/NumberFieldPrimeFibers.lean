import EValuesFactorization.NumberFieldFinitePlaceIntegrality
import Mathlib.Data.Finset.Preimage
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Int.Basic

/-! Enumeration of the actual finite places above each rational prime,
using the ramification and inertia identity for the uniform bound. -/

noncomputable section

open NumberField IsDedekindDomain
open scoped Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- The positive generator of the contraction of the place ideal to `ℤ`. -/
def finitePlaceRationalPrime (v : FinitePlace K) : ℕ :=
  (Submodule.IsPrincipal.generator (v.maximalIdeal.asIdeal.under ℤ)).natAbs

theorem span_finitePlaceRationalPrime (v : FinitePlace K) :
    Ideal.span ({(finitePlaceRationalPrime v : ℤ)} : Set ℤ) = v.maximalIdeal.asIdeal.under ℤ := by
  rw [finitePlaceRationalPrime, Int.span_natAbs]
  exact Submodule.IsPrincipal.span_singleton_generator _

theorem finitePlaceRationalPrime_prime (v : FinitePlace K) :
    (finitePlaceRationalPrime v).Prime := by
  let P := v.maximalIdeal.asIdeal
  have hP : P ≠ ⊥ := v.maximalIdeal.ne_bot
  have hUnder : P.under ℤ ≠ ⊥ := fun h => hP (Ideal.eq_bot_of_comap_eq_bot h)
  have hNe : (finitePlaceRationalPrime v : ℤ) ≠ 0 := by
    intro h
    exact hUnder ((span_finitePlaceRationalPrime v).symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hPrime : Prime (finitePlaceRationalPrime v : ℤ) := by
    rw [← Ideal.span_singleton_prime hNe, span_finitePlaceRationalPrime]
    exact Ideal.IsPrime.under ℤ P
  simpa only [Int.natAbs_natCast] using Int.prime_iff_natAbs_prime.mp hPrime

instance finitePlaceRationalPrime_fact (v : FinitePlace K) : Fact (finitePlaceRationalPrime v).Prime :=
  ⟨finitePlaceRationalPrime_prime v⟩

private theorem int_primeSpan_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span ({(p : ℤ)} : Set ℤ) ≠ ⊥ :=
  fun h => hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))

private theorem int_primeSpan_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
  ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))).isMaximal (int_primeSpan_ne_bot hp)

private theorem nat_eq_of_int_span_eq {p q : ℕ}
    (h : Ideal.span ({(p : ℤ)} : Set ℤ) = Ideal.span ({(q : ℤ)} : Set ℤ)) : p = q := by
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    apply Ideal.mem_span_singleton.mp
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  · apply Int.natCast_dvd_natCast.mp
    apply Ideal.mem_span_singleton.mp
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)

private theorem finitePlace_ideal_injective :
    Function.Injective (fun v : FinitePlace K => v.maximalIdeal.asIdeal) :=
  fun _ _ h => FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)

/-- The finite set of actual places above a rational prime. -/
def numberFieldPrimeFiber (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (FinitePlace K) :=
  if p.Prime then
    (primesOverFinset (Ideal.span ({(p : ℤ)} : Set ℤ)) (𝓞 K)).preimage
      (fun v => v.maximalIdeal.asIdeal) finitePlace_ideal_injective.injOn
  else ∅

@[simp]
theorem mem_numberFieldPrimeFiber_iff (p : ℕ) (v : FinitePlace K) :
    v ∈ numberFieldPrimeFiber K p ↔ finitePlaceRationalPrime v = p := by
  by_cases hp : p.Prime
  · let Q := Ideal.span ({(p : ℤ)} : Set ℤ)
    have hQ : Q ≠ ⊥ := int_primeSpan_ne_bot hp
    letI : Q.IsMaximal := int_primeSpan_isMaximal hp
    rw [numberFieldPrimeFiber, if_pos hp, Finset.mem_preimage]
    change v.maximalIdeal.asIdeal ∈ (↑(primesOverFinset Q (𝓞 K)) : Set _) ↔ _
    rw [coe_primesOverFinset hQ]
    constructor
    · intro h
      apply nat_eq_of_int_span_eq
      rw [span_finitePlaceRationalPrime]
      exact h.2.over.symm
    · intro h
      exact ⟨v.maximalIdeal.isPrime, ⟨by
        rw [← span_finitePlaceRationalPrime v, h]⟩⟩
  · rw [numberFieldPrimeFiber, if_neg hp]
    simp only [Finset.not_mem_empty, false_iff]
    exact fun h => hp (h ▸ finitePlaceRationalPrime_prime v)

/-- There are at most `[K:ℚ]` places above each rational prime. -/
theorem numberFieldPrimeFiber_card_le_finrank (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    (numberFieldPrimeFiber K p).card ≤ Module.finrank ℚ K := by
  by_cases hp : p.Prime
  · let Q := Ideal.span ({(p : ℤ)} : Set ℤ)
    have hQ : Q ≠ ⊥ := int_primeSpan_ne_bot hp
    letI : Q.IsMaximal := int_primeSpan_isMaximal hp
    let s := primesOverFinset Q (𝓞 K)
    have hF (P : Ideal (𝓞 K)) (hP : P ∈ s) :
        1 ≤ Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) Q P * Ideal.inertiaDeg Q P := by
      have hOver : P ∈ Ideal.primesOver Q (𝓞 K) := by
        rw [← coe_primesOverFinset hQ]
        exact hP
      letI : P.LiesOver Q := hOver.2
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (Ideal.Factors.ramificationIdx_ne_zero Q ⟨P, hP⟩) (Ideal.inertiaDeg_pos Q P).ne')
    calc
      (numberFieldPrimeFiber K p).card ≤ s.card := by
        rw [numberFieldPrimeFiber, if_pos hp, Finset.card_preimage]
        exact Finset.card_filter_le _ _
      _ ≤ ∑ P ∈ s, Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) Q P * Ideal.inertiaDeg Q P := by
        simpa using Finset.sum_le_sum hF
      _ = _ := Ideal.sum_ramification_inertia (𝓞 K) Q ℚ K hQ
  · simp [numberFieldPrimeFiber, hp]

end EValuesFactorization
