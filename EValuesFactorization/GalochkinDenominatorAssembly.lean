import EValuesFactorization.BombieriGalochkinSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Factorization.Basic

/-! Assembly of nonnegative logarithmic costs at rational primes into a
positive integer clearing denominator. -/

noncomputable section

open Filter
open scoped Asymptotics

namespace EValuesFactorization

/-- Sum of the rounding costs at the primes through the cutoff. -/
theorem sum_log_rationalPrimesUpTo_le (n : ℕ) :
    (∑ p ∈ rationalPrimesUpTo n, Real.log (p : ℝ)) ≤ (n : ℝ) * Real.log 16 := by
  refine (Finset.sum_le_sum (g := fun p => dworkRobbaPrimeLogCorrection p n) ?_).trans
    (sum_dworkRobbaPrimeLogCorrection_le n)
  intro p hp
  obtain ⟨hn, hp⟩ := Finset.mem_filter.mp hp
  have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have he : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  unfold dworkRobbaPrimeLogCorrection
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast he)

private def roundedPrimeExponents (s : Finset ℕ) (cost : ℕ → ℝ) : ℕ →₀ ℕ :=
  Finsupp.onFinset s (fun p => if p ∈ s then ⌈cost p / Real.log (p : ℝ)⌉₊ else 0)
    (fun p hp => by by_contra hn; exact hp (if_neg hn))

/-- The prime product of the upward-rounded exponents needed to cover
the logarithmic costs. -/
def roundedPrimeDenominator (s : Finset ℕ) (cost : ℕ → ℝ) : ℕ :=
  (roundedPrimeExponents s cost).prod (· ^ ·)

private theorem mem_of_mem_roundedPrimeExponents {s : Finset ℕ} {cost : ℕ → ℝ} {p : ℕ}
    (hp : p ∈ (roundedPrimeExponents s cost).support) : p ∈ s := by
  have h := Finsupp.mem_support_iff.mp hp
  by_contra hn
  exact h (by simp [roundedPrimeExponents, hn])

theorem roundedPrimeDenominator_pos (s : Finset ℕ) (cost : ℕ → ℝ)
    (hPrime : ∀ p ∈ s, p.Prime) : 0 < roundedPrimeDenominator s cost := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hPrime p (mem_of_mem_roundedPrimeExponents hp)).pos _

/-- The integer denominator covers every local cost on the chosen prime set.
A local-to-global integrality criterion can use this inequality. -/
theorem cost_le_roundedPrimeDenominator_factorization {s : Finset ℕ} (cost : ℕ → ℝ)
    (hPrime : ∀ p ∈ s, p.Prime) {p : ℕ} (hp : p ∈ s) :
    cost p ≤ ((roundedPrimeDenominator s cost).factorization p : ℝ) * Real.log (p : ℝ) := by
  have hLog : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (hPrime p hp).one_lt)
  unfold roundedPrimeDenominator
  rw [Nat.prod_pow_factorization_eq_self (fun q hq => hPrime q (mem_of_mem_roundedPrimeExponents hq))]
  refine (div_le_iff₀ hLog).mp ?_
  simpa [roundedPrimeExponents, hp] using Nat.le_ceil (cost p / Real.log (p : ℝ))

/-- The logarithm of the constructed denominator is at most the sum of the
costs plus one logarithm per possible denominator prime. -/
theorem log_roundedPrimeDenominator_le {s : Finset ℕ} (cost : ℕ → ℝ)
    (hPrime : ∀ p ∈ s, p.Prime) (hCost : ∀ p ∈ s, 0 ≤ cost p) :
    Real.log (roundedPrimeDenominator s cost : ℝ) ≤
      ∑ p ∈ s, (cost p + Real.log (p : ℝ)) := by
  unfold roundedPrimeDenominator
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
  · refine (Finset.sum_le_sum (g := fun p => cost p + Real.log (p : ℝ)) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp => mem_of_mem_roundedPrimeExponents hp)
        (fun p hp _ => add_nonneg (hCost p hp) (Real.log_natCast_nonneg p)))
    intro p hp
    have hps := mem_of_mem_roundedPrimeExponents hp
    have hLog : 0 < Real.log (p : ℝ) :=
      Real.log_pos (by exact_mod_cast (hPrime p hps).one_lt)
    rw [Nat.cast_pow, Real.log_pow]
    have hRound := (Nat.ceil_lt_add_one (div_nonneg (hCost p hps) hLog.le)).le
    calc
      _ ≤ (cost p / Real.log (p : ℝ) + 1) * Real.log (p : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by simpa [roundedPrimeExponents, hps] using hRound) hLog.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ hLog.ne', one_mul]
  · intro p hp
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (by exact_mod_cast (hPrime p (mem_of_mem_roundedPrimeExponents hp)).ne_zero)

/-- Exponential bounds for a positive denominator follow from linear bounds
for its logarithm. -/
theorem exponential_denominator_of_linear_logCost (denominator : ℕ → ℕ)
    (hPos : ∀ n, 0 < denominator n)
    (hLinear : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, Real.log (denominator n : ℝ) ≤ B * (n : ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denominator n : ℝ) ≤ B ^ n := by
  obtain ⟨B, hB, h⟩ := hLinear
  refine ⟨Real.exp B, Real.one_le_exp_iff.mpr hB, fun n => ?_⟩
  rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by exact_mod_cast hPos n), mul_comm]
  exact h n

private theorem roundedPrimeDenominator_eq_one_of_cost_nonpos {s : Finset ℕ} (cost : ℕ → ℝ)
    (hCost : ∀ p ∈ s, cost p ≤ 0) : roundedPrimeDenominator s cost = 1 := by
  have hZero : roundedPrimeExponents s cost = 0 := by
    ext p
    by_cases hp : p ∈ s
    · have hNonpos := div_nonpos_of_nonpos_of_nonneg (hCost p hp) (Real.log_natCast_nonneg p)
      simp [roundedPrimeExponents, hp, Nat.ceil_eq_zero.mpr hNonpos]
    · simp [roundedPrimeExponents, hp]
  simp [roundedPrimeDenominator, hZero]

/-- Rounding prime exponents preserves the logarithmic denominator growth
bound, including a fixed finite set of exceptional primes. -/
theorem log_roundedPrimeDenominator_le_of_costSum
    (exceptional : Finset ℕ) (hExceptional : ∀ p ∈ exceptional, p.Prime)
    (cost : ℕ → ℕ → ℝ) (budget : ℕ → ℝ) (C : ℝ)
    (hCost : ∀ n p, 0 ≤ cost n p)
    (hSum : ∀ n, (∑ p ∈ rationalPrimesUpTo n ∪ exceptional, cost n p) ≤
      (n : ℝ) * (budget n + C)) (n : ℕ) :
    Real.log (roundedPrimeDenominator (rationalPrimesUpTo n ∪ exceptional) (cost n) : ℝ) ≤
      (n : ℝ) * (budget n + (C + Real.log 16 + ∑ p ∈ exceptional, Real.log (p : ℝ))) := by
  by_cases hn : n = 0
  · subst n
    have hSum0 : (∑ p ∈ rationalPrimesUpTo 0 ∪ exceptional, cost 0 p) ≤ 0 := by simpa using hSum 0
    have h0 (p : ℕ) (hp : p ∈ rationalPrimesUpTo 0 ∪ exceptional) : cost 0 p ≤ 0 :=
      (Finset.single_le_sum (fun q _ => hCost 0 q) hp).trans hSum0
    rw [roundedPrimeDenominator_eq_one_of_cost_nonpos _ h0]
    simp
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hPrimes (p : ℕ) (hp : p ∈ rationalPrimesUpTo n ∪ exceptional) : p.Prime :=
    (Finset.mem_union.mp hp).elim (fun h => (Finset.mem_filter.mp h).2) (hExceptional p)
  have hExceptions : 0 ≤ ∑ p ∈ exceptional, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hSub : rationalPrimesUpTo n ⊆ rationalPrimesUpTo n ∪ exceptional := Finset.subset_union_left
  have hRound : (∑ p ∈ rationalPrimesUpTo n ∪ exceptional, Real.log (p : ℝ)) ≤
      (∑ p ∈ rationalPrimesUpTo n, Real.log (p : ℝ)) + ∑ p ∈ exceptional, Real.log (p : ℝ) := by
    rw [← Finset.sum_sdiff hSub, add_comm]
    apply add_le_add_left
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
    intro p hp
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp hp).resolve_left hn
  calc
    _ ≤ ∑ p ∈ rationalPrimesUpTo n ∪ exceptional, (cost n p + Real.log (p : ℝ)) :=
      log_roundedPrimeDenominator_le _ hPrimes fun p _ => hCost n p
    _ ≤ (n : ℝ) * (budget n + C) + ((n : ℝ) * Real.log 16 +
        (n : ℝ) * ∑ p ∈ exceptional, Real.log (p : ℝ)) := by
      rw [Finset.sum_add_distrib]
      apply add_le_add (hSum n)
      exact hRound.trans (add_le_add (sum_log_rationalPrimesUpTo_le n)
        (le_mul_of_one_le_left hExceptions hn1))
    _ = _ := by ring

/-- A bounded defect budget gives exponential growth of the assembled
denominator. A sublogarithmic budget gives logarithmic growth `o(n log n)`. -/
theorem roundedPrimeDenominator_growth_of_defectBudget
    (exceptional : Finset ℕ) (hExceptional : ∀ p ∈ exceptional, p.Prime)
    (cost : ℕ → ℕ → ℝ) (budget : ℕ → ℝ) (C : ℝ)
    (hCost : ∀ n p, 0 ≤ cost n p)
    (hSum : ∀ n, (∑ p ∈ rationalPrimesUpTo n ∪ exceptional, cost n p) ≤
      (n : ℝ) * (budget n + C)) :
    let d (n : ℕ) := roundedPrimeDenominator (rationalPrimesUpTo n ∪ exceptional) (cost n)
    ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B ^ n) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        (fun n => Real.log (d n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) := by
  let d (n : ℕ) := roundedPrimeDenominator (rationalPrimesUpTo n ∪ exceptional) (cost n)
  have hPos (n : ℕ) : 0 < d n :=
    roundedPrimeDenominator_pos _ _ fun p hp =>
      (Finset.mem_union.mp hp).elim (fun h => (Finset.mem_filter.mp h).2) (hExceptional p)
  let C' := C + Real.log 16 + ∑ p ∈ exceptional, Real.log (p : ℝ)
  have hBound (n : ℕ) : Real.log (d n : ℝ) ≤ (n : ℝ) * (budget n + C') :=
    log_roundedPrimeDenominator_le_of_costSum exceptional hExceptional cost budget C hCost hSum n
  exact ⟨fun hStrict => exponential_denominator_of_linear_logCost d hPos
      (linear_logCost_of_bounded_defectBudget _ budget C' hBound hStrict),
    fun hBroad => littleO_logCost_of_littleO_defectBudget _ budget C'
      (fun n => Real.log_natCast_nonneg (d n)) hBound hBroad⟩

private theorem mul_log_le_four_mul_log_factorial (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) ≤ 4 * Real.log (n.factorial : ℝ) := by
  let m := n / 2
  have hm : m ≤ n := by omega
  have hTwo : 2 ≤ m + 1 := by omega
  have hBound : n ≤ (m + 1) ^ 2 := by
    calc
      n ≤ 2 * (m + 1) := by omega
      _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hTwo
      _ = _ := (pow_two _).symm
  have hPowBound : (m + 1) ^ (n - m) ≤ n.factorial := by
    calc
      _ ≤ m.factorial * (m + 1) ^ (n - m) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ (m + (n - m)).factorial := Nat.factorial_mul_pow_le_factorial
      _ = _ := by rw [Nat.add_sub_of_le hm]
  have hLog := Real.log_le_log (by positivity : 0 < (n : ℝ))
    (show (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 by exact_mod_cast hBound)
  have hFactorial := Real.log_le_log (by positivity : 0 < ((m + 1 : ℕ) : ℝ) ^ (n - m))
    (show ((m + 1 : ℕ) : ℝ) ^ (n - m) ≤ (n.factorial : ℝ) by exact_mod_cast hPowBound)
  rw [Real.log_pow] at hLog hFactorial
  have hHalf : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2 * (n - m) by omega)
  calc
    _ ≤ (2 * ((n - m : ℕ) : ℝ)) * ((2 : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul hHalf (by simpa using hLog) (Real.log_natCast_nonneg _) (by positivity)
    _ = 4 * (((n - m : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFactorial (by norm_num)

/-- Sub-`n log n` growth of a logarithmic denominator gives the broad
factorial bound for every positive exponent, eventually. -/
theorem eventually_denominator_le_factorial_rpow_of_littleO (denominator : ℕ → ℕ)
    (hPos : ∀ n, 0 < denominator n)
    (hGrowth : (fun n => Real.log (denominator n : ℝ)) =o[atTop]
      fun n => (n : ℝ) * Real.log (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (denominator n : ℝ) ≤ (n.factorial : ℝ) ^ ε := by
  have hSmall := Asymptotics.isLittleO_iff.mp hGrowth (show 0 < ε / 4 by positivity)
  filter_upwards [hSmall, eventually_ge_atTop (2 : ℕ)] with n hn hnTwo
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))] at hn
  apply (Real.log_le_log_iff (by exact_mod_cast hPos n)
    (Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos n) ε)).mp
  rw [Real.log_rpow (by exact_mod_cast Nat.factorial_pos n)]
  calc
    _ ≤ (ε / 4) * ((n : ℝ) * Real.log (n : ℝ)) := hn
    _ ≤ (ε / 4) * (4 * Real.log (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_log_le_four_mul_log_factorial n hnTwo) (by positivity)
    _ = _ := by ring

/-- The broad factorial bound holds at every index after enlarging its
constant for the finitely many indices before the eventual bound. -/
theorem denominator_le_factorial_rpow_of_littleO (denominator : ℕ → ℕ)
    (hPos : ∀ n, 0 < denominator n)
    (hGrowth : (fun n => Real.log (denominator n : ℝ)) =o[atTop]
      fun n => (n : ℝ) * Real.log (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denominator n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_denominator_le_factorial_rpow_of_littleO denominator hPos hGrowth hε)
  let B : ℝ := max 1 (((Finset.range N).sup denominator : ℕ) : ℝ)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, fun n => ?_⟩
  have hF : 1 ≤ (n.factorial : ℝ) ^ ε := Real.one_le_rpow
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)) hε.le
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_mul_of_one_le_left (zero_le_one.trans hF) hB)
  · have hSup := Finset.le_sup (f := denominator) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    have hD : (denominator n : ℝ) ≤ B :=
      (Nat.cast_le.mpr hSup).trans (le_max_right _ _)
    exact hD.trans (le_mul_of_one_le_right (zero_le_one.trans hB) hF)

end EValuesFactorization
