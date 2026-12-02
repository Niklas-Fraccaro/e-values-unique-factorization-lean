import EValuesFactorization.RadiusDefect
import LogJetLCMExponential
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Global summation of a local Dwork--Robba estimate. -/

noncomputable section

open Filter StrictEUnit
open scoped Asymptotics

namespace EValuesFactorization

/-- The rational primes through a coefficient cutoff. -/
def rationalPrimesUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

/-- The logarithm of the largest inverse p-adic norm of an integer through the cutoff. -/
def dworkRobbaPrimeLogCorrection (p n : ℕ) : ℝ := (Nat.log p n : ℝ) * Real.log (p : ℝ)

theorem dworkRobbaPrimeLogCorrection_nonneg (p n : ℕ) :
    0 ≤ dworkRobbaPrimeLogCorrection p n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- The global correction in the sharper Dwork--Robba bound grows only linearly.
It is bounded by the logarithm of the prefix least common multiple. -/
theorem sum_dworkRobbaPrimeLogCorrection_le (n : ℕ) :
    (∑ p ∈ rationalPrimesUpTo n, dworkRobbaPrimeLogCorrection p n) ≤
      (n : ℝ) * Real.log 16 := by
  by_cases hn : n = 0
  · subst n
    simp [rationalPrimesUpTo, dworkRobbaPrimeLogCorrection]
  let L := logJetLCM n
  have hL : 0 < L := logJetLCM_pos n
  have hSub : rationalPrimesUpTo n ⊆ L.primeFactors := by
    intro p hp
    obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp, logJetLCM_dvd n p hp.pos (by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hb), hL.ne'⟩
  have hLog : Real.log (L : ℝ) =
      ∑ p ∈ L.primeFactors, (L.factorization p : ℝ) * Real.log (p : ℝ) :=
    Real.log_nat_eq_sum_factorization L
  calc
    _ ≤ ∑ p ∈ rationalPrimesUpTo n, (L.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hPrime := (Finset.mem_filter.mp hp).2
      have hDvd : p ^ Nat.log p n ∣ L := logJetLCM_dvd n _ (pow_pos hPrime.pos _)
        (Nat.pow_log_le_self p hn)
      have he := (hPrime.pow_dvd_iff_le_factorization hL.ne').mp hDvd
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he)
        (Real.log_nonneg (by exact_mod_cast hPrime.one_le))
    _ ≤ ∑ p ∈ L.primeFactors, (L.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSub
      intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = Real.log (L : ℝ) := hLog.symm
    _ ≤ Real.log ((16 : ℝ) ^ n) :=
      Real.log_le_log (by exact_mod_cast hL) (logJetLCM_real_le_sixteen_pow n)
    _ = _ := Real.log_pow _ _

section PlaceSum

variable {ι : Type*} [DecidableEq ι]

/-- The union of the supplied finite place fibers at primes through the cutoff. -/
def finitePlacesUpTo (fiber : ℕ → Finset ι) (n : ℕ) : Finset ι :=
  (rationalPrimesUpTo n).biUnion fiber

/-- The Dwork--Robba prime cost remains linear under bounded total weight
above each rational prime. -/
theorem sum_place_dworkRobbaPrimeLogCorrection_le (fiber : ℕ → Finset ι) (primeOf : ι → ℕ)
    (hFiber : ∀ p v, v ∈ fiber p → primeOf v = p) (w : ι → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hWeights : ∀ p, (∑ v ∈ fiber p, w v) ≤ W) (n : ℕ) :
    (∑ v ∈ finitePlacesUpTo fiber n, w v * dworkRobbaPrimeLogCorrection (primeOf v) n) ≤
      W * ((n : ℝ) * Real.log 16) := by
  have hDisjoint : (↑(rationalPrimesUpTo n) : Set ℕ).PairwiseDisjoint fiber := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun v hp hq => hpq ?_
    exact (hFiber p v hp).symm.trans (hFiber q v hq)
  unfold finitePlacesUpTo
  rw [Finset.sum_biUnion hDisjoint]
  calc
    _ ≤ ∑ p ∈ rationalPrimesUpTo n, W * dworkRobbaPrimeLogCorrection p n := by
      apply Finset.sum_le_sum
      intro p _
      have hEq : (∑ v ∈ fiber p, w v * dworkRobbaPrimeLogCorrection (primeOf v) n) =
          (∑ v ∈ fiber p, w v) * dworkRobbaPrimeLogCorrection p n := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv => by rw [hFiber p v hv]
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (hWeights p) (dworkRobbaPrimeLogCorrection_nonneg p n)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_dworkRobbaPrimeLogCorrection_le n) hW

variable (fiber : ℕ → Finset ι) (primeOf : ι → ℕ)
  (hFiber : ∀ p v, v ∈ fiber p → primeOf v = p)
  (w : ι → ℝ) (W : ℝ) (hW : 0 ≤ W) (hWeights : ∀ p, (∑ v ∈ fiber p, w v) ≤ W)
  (κ : ℝ) (hκ : 0 ≤ κ) (exceptional : Finset ι) (badRate defect : ι → ℝ)
  (localCost : ℕ → ι → ℝ)
  (hDefect : ∀ v, 0 ≤ defect v) (hw : ∀ v, 0 ≤ w v)
  (hLocal : ∀ n v, v ∉ exceptional →
    localCost n v ≤ (n : ℝ) * defect v + κ * (w v * dworkRobbaPrimeLogCorrection (primeOf v) n))
  (hBad : ∀ n v, v ∈ exceptional → localCost n v ≤ (n : ℝ) * badRate v)

include hFiber hW hWeights hκ hDefect hw hLocal hBad in
/-- Global summation of the local Dwork--Robba inequality in unnormalized
logarithmic units. `κ` is the rank minus one in the analytic application. -/
theorem sum_localCost_le_of_dworkRobba (n : ℕ) :
    (∑ v ∈ finitePlacesUpTo fiber n ∪ exceptional, localCost n v) ≤ (n : ℝ) *
      ((∑ v ∈ finitePlacesUpTo fiber n, defect v) + κ * W * Real.log 16 +
        ∑ v ∈ exceptional, badRate v) := by
  let s := finitePlacesUpTo fiber n
  let f (v : ι) := (n : ℝ) * defect v + κ * (w v * dworkRobbaPrimeLogCorrection (primeOf v) n)
  have hF (v : ι) : 0 ≤ f v := by
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDefect v))
      (mul_nonneg hκ (mul_nonneg (hw v) (dworkRobbaPrimeLogCorrection_nonneg _ _)))
  have hPoint (v : ι) (hv : v ∈ s ∪ exceptional) :
      localCost n v ≤ (if v ∈ s then f v else 0) +
        if v ∈ exceptional then (n : ℝ) * badRate v else 0 := by
    by_cases he : v ∈ exceptional
    · rw [if_pos he]
      refine (hBad n v he).trans (le_add_of_nonneg_left ?_)
      split_ifs
      · exact hF v
      · exact le_rfl
    · have hvs := (Finset.mem_union.mp hv).resolve_right he
      simpa only [if_pos hvs, if_neg he, add_zero, f] using hLocal n v he
  have hS : ((s ∪ exceptional).filter (· ∈ s)) = s := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hE : ((s ∪ exceptional).filter (· ∈ exceptional)) = exceptional := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  calc
    _ ≤ ∑ v ∈ s ∪ exceptional, ((if v ∈ s then f v else 0) +
          if v ∈ exceptional then (n : ℝ) * badRate v else 0) := Finset.sum_le_sum hPoint
    _ = (∑ v ∈ s, f v) + (n : ℝ) * ∑ v ∈ exceptional, badRate v := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hS, hE, Finset.mul_sum]
    _ = (n : ℝ) * (∑ v ∈ s, defect v) +
        κ * (∑ v ∈ s, w v * dworkRobbaPrimeLogCorrection (primeOf v) n) +
          (n : ℝ) * ∑ v ∈ exceptional, badRate v := by
      simp only [f, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have hSum := mul_le_mul_of_nonneg_left
        (sum_place_dworkRobbaPrimeLogCorrection_le fiber primeOf hFiber w W hW hWeights n) hκ
      change κ * (∑ v ∈ s, _) ≤ _ at hSum
      calc
        _ ≤ (n : ℝ) * (∑ v ∈ s, defect v) + κ * (W * ((n : ℝ) * Real.log 16)) +
            (n : ℝ) * ∑ v ∈ exceptional, badRate v := by gcongr
        _ = _ := by ring

end PlaceSum

/-- A logarithmic cost with a bounded defect budget grows at most linearly. -/
theorem linear_logCost_of_bounded_defectBudget (cost budget : ℕ → ℝ) (C : ℝ)
    (hBound : ∀ n, cost n ≤ (n : ℝ) * (budget n + C))
    (hBudget : ∃ B, ∀ n, budget n ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, cost n ≤ B * (n : ℝ) := by
  obtain ⟨B, hB⟩ := hBudget
  refine ⟨max 0 (B + C), le_max_left _ _, fun n => (hBound n).trans ?_⟩
  rw [mul_comm (max 0 (B + C))]
  exact mul_le_mul_of_nonneg_left ((add_le_add_right (hB n) C).trans (le_max_right _ _))
    (Nat.cast_nonneg _)

/-- A nonnegative logarithmic cost with a sublogarithmic defect budget is
sublinear relative to `n log n`. -/
theorem littleO_logCost_of_littleO_defectBudget (cost budget : ℕ → ℝ) (C : ℝ)
    (hCost : ∀ n, 0 ≤ cost n)
    (hBound : ∀ n, cost n ≤ (n : ℝ) * (budget n + C))
    (hBudget : budget =o[atTop] fun n => Real.log (n : ℝ)) :
    cost =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have hHalf : 0 < ε / 2 := half_pos hε
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Asymptotics.isLittleO_iff.mp hBudget hHalf,
    (tendsto_atTop.mp hLog) 0, (tendsto_atTop.mp hLog) (C / (ε / 2))] with n hn hLogNonneg hC
  rw [Real.norm_of_nonneg (hCost n),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hLogNonneg)]
  rw [Real.norm_of_nonneg hLogNonneg] at hn
  have hC' : C ≤ (ε / 2) * Real.log (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hHalf).mp hC
  calc
    cost n ≤ (n : ℝ) * (budget n + C) := hBound n
    _ ≤ (n : ℝ) * ((ε / 2) * Real.log (n : ℝ) + (ε / 2) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans hn) hC') (Nat.cast_nonneg n)
    _ = _ := by ring

end EValuesFactorization
