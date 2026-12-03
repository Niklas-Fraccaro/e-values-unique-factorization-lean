import EValuesFactorization.PadicDivisorRecurrence
import Mathlib.NumberTheory.Padics.RingHoms

/-! Rational exponents with denominators divisible by p are harmless at a fixed place. -/

noncomputable section

open Finset IsUltrametricDist
open scoped PowerSeries ENNReal NNReal

namespace EValuesFactorization

private theorem padicRationalDivisorFactor_le_one_of_dvd_den (p : ℕ) [Fact p.Prime]
    (a : ℚ) (ha : p ∣ a.den) (n : ℕ) : padicRationalDivisorFactor p a n ≤ 1 := by
  have haNorm : 1 < ‖(a : ℚ_[p])‖ := by
    by_contra! h
    have hOne := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den a h)
    have hLt := (PadicInt.norm_lt_one_iff_dvd (a.den : ℤ_[p])).mpr
      ((Nat.castRingHom ℤ_[p]).map_dvd ha)
    exact hLt.ne hOne
  have hm : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := norm_natCast_le_one _ _
  unfold padicRationalDivisorFactor
  split_ifs
  · exact le_rfl
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
    rw [norm_neg]
    exact (hm.trans_lt haNorm).ne), norm_neg, max_eq_right (hm.trans haNorm.le)]
  exact inv_le_one_of_one_le₀ haNorm.le

/-- A prefix recurrence with any finite rational residue spectrum gives a
positive radius. Only the p-integral roots contribute small divisors. -/
theorem matrixPowerSeriesRadius_pos_of_padicRationalDivisorRecurrence
    (p : ℕ) [Fact p.Prime] {ι J K : Type*} [Fintype J] [NontriviallyNormedField K]
    (s : Finset ι) (a : ι → ℚ) (Y : Matrix J J K⟦X⟧)
    (L : ℝ≥0) (hL : 1 ≤ L) (b : ℕ → ℝ) (N : ℕ) (hb : ∀ n, 0 ≤ b n)
    (hNorm : ∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖ ≤ b n)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
      b (n + 1) ≤ ((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) :
    0 < matrixPowerSeriesRadius Y := by
  classical
  let t := s.filter (fun k => ¬ p ∣ (a k).den)
  let f (n : ℕ) (k : ι) := padicRationalDivisorFactor p (a k) n
  have hProd (n : ℕ) : (∏ k ∈ s, f n k) ≤ ∏ k ∈ t, f n k := by
    calc
      _ = (∏ k ∈ t, f n k) * ∏ k ∈ s.filter (fun k => p ∣ (a k).den), f n k := by
        symm
        simpa only [t, not_not] using prod_filter_mul_prod_filter_not s
          (fun k => ¬ p ∣ (a k).den) (f n)
      _ ≤ _ := mul_le_of_le_one_right
        (prod_nonneg fun k _ => by unfold f padicRationalDivisorFactor; split_ifs <;> positivity)
        (prod_le_one (fun k _ => by unfold f padicRationalDivisorFactor; split_ifs <;> positivity)
          (fun k hk => padicRationalDivisorFactor_le_one_of_dvd_den p (a k) (mem_filter.mp hk).2 n))
  have hBound := factorial_div_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence
    p t a (fun k hk => (mem_filter.mp hk).2) Y L hL b N hNorm (fun n hn c hc =>
      (hStep n hn c hc).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hProd n) (NNReal.coe_nonneg _))
        ((hb 0).trans (hc 0 (Nat.zero_le n)))))
  exact (ENNReal.div_pos (ENNReal.pow_pos (ENNReal.coe_pos.mpr (padicFactorialRadius_pos p)) _).ne'
    ENNReal.coe_ne_top).trans_le hBound

end EValuesFactorization
