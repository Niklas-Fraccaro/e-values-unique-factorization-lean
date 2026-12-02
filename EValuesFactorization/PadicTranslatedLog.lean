import EValuesFactorization.PowerSeriesGaugeRadius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The formal logarithm used to translate a unipotent regular-singular block. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- The expansion of `log (1 + X / t)` with zero constant term. -/
def translatedPowerSeriesLog (t : K) : K⟦X⟧ :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => (-t⁻¹) ^ n * t⁻¹ / ((n + 1 : ℕ) : K)

@[simp] theorem constantCoeff_translatedPowerSeriesLog (t : K) :
    PowerSeries.constantCoeff K (translatedPowerSeriesLog t) = 0 :=
  PowerSeries.constantCoeff_mk

private theorem coeff_derivative_translatedPowerSeriesLog [CharZero K] (t : K) (n : ℕ) :
    PowerSeries.coeff K n (PowerSeries.derivative K (translatedPowerSeriesLog t)) =
      (-t⁻¹) ^ n * t⁻¹ := by
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [PowerSeries.coeff_derivative, translatedPowerSeriesLog, PowerSeries.coeff_mk]
  change ((-t⁻¹) ^ n * t⁻¹ / ((n + 1 : ℕ) : K)) * ((n : K) + 1) =
    (-t⁻¹) ^ n * t⁻¹
  simpa only [Nat.cast_add, Nat.cast_one] using
    (div_mul_cancel₀ ((-t⁻¹) ^ n * t⁻¹) hn)

/-- The translated Euler derivative of the logarithm is one. -/
theorem translatedPowerSeriesLog_equation [CharZero K] {t : K} (ht : t ≠ 0) :
    (PowerSeries.C K t + PowerSeries.X) *
      PowerSeries.derivative K (translatedPowerSeriesLog t) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, coeff_derivative_translatedPowerSeriesLog]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, pow_zero, one_mul, add_zero, mul_inv_cancel₀ ht,
      PowerSeries.coeff_one, if_pos rfl]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_derivative_translatedPowerSeriesLog, pow_succ]
    rw [PowerSeries.coeff_one, if_neg n.succ_ne_zero]
    calc
      _ = (1 - t * t⁻¹) * ((-t⁻¹) ^ n * t⁻¹) := by ring
      _ = 0 := by rw [mul_inv_cancel₀ ht, sub_self, zero_mul]

section Norm

variable {L : Type*} [NontriviallyNormedField L]

private theorem norm_inv_natCast_le (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} (hn : n ≠ 0) :
    ‖((n : L)⁻¹)‖ ≤ (n : ℝ) := by
  have h := Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr hn : (n : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast] at h
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap', h,
    ← zpow_neg, neg_neg, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p) (n := n))

/-- The logarithmic factor has at least the radius equal to the norm of the
nonzero center. The growth from its integer denominators is only linear. -/
theorem le_powerSeriesRadius_translatedPowerSeriesLog (p : ℕ)
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] {t : L} (ht : t ≠ 0) :
    (‖t‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (translatedPowerSeriesLog t) := by
  refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
  let F := FormalMultilinearSeries.ofScalars L
    (fun n => PowerSeries.coeff L n (translatedPowerSeriesLog t))
  apply F.le_radius_of_summable_norm
  let q : ℝ := (s : ℝ) / ‖t‖
  have hq₀ : 0 ≤ q := div_nonneg s.coe_nonneg (norm_nonneg t)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq₀, div_lt_one (norm_pos_iff.mpr ht)]
    exact_mod_cast ENNReal.coe_lt_coe.mp hs
  apply (summable_pow_mul_geometric_of_norm_lt_one 1 hq).of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg s.coe_nonneg n))
  intro n
  rw [pow_one]
  simp only [F, FormalMultilinearSeries.ofScalars_norm]
  cases n with
  | zero => simp [translatedPowerSeriesLog]
  | succ n =>
    dsimp only [q]
    rw [translatedPowerSeriesLog, PowerSeries.coeff_mk, norm_div, norm_mul, norm_pow,
      norm_neg, norm_inv, div_eq_mul_inv, ← pow_succ, div_pow, div_eq_mul_inv, ← inv_pow]
    have hn := norm_inv_natCast_le p (L := L) n.succ_ne_zero
    rw [norm_inv] at hn
    calc
      _ = ‖(n.succ : L)‖⁻¹ * ((s : ℝ) ^ n.succ * ‖t‖⁻¹ ^ n.succ) := by
        simp only [Nat.succ_eq_add_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (mul_nonneg (pow_nonneg s.coe_nonneg _)
        (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _))

end Norm
end EValuesFactorization
