import Stage41GeometricEntireSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Entire sums of the literal factorial-normalized series in both E-classes. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit Filter
open scoped Topology NNReal ENNReal

private theorem summable_pow_div_sqrt_factorial {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun n : ℕ => r ^ n / Real.sqrt (n.factorial : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * r) ^ 2)
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hl : (2 * r) ^ 2 ≤ (n : ℝ) + 1 := hN.trans
    ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hroot := Real.le_sqrt_of_sq_le hl
  have hRatio : r / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    linarith
  have hNon (j : ℕ) : 0 ≤ r ^ j / Real.sqrt (j.factorial : ℝ) := by positivity
  rw [Real.norm_of_nonneg (hNon (n + 1)), Real.norm_of_nonneg (hNon n)]
  have hRec : r ^ (n + 1) / Real.sqrt ((n + 1).factorial : ℝ) =
      (r / Real.sqrt ((n : ℝ) + 1)) * (r ^ n / Real.sqrt (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
      Real.sqrt_mul hp.le]
    rw [div_mul_div_comm, mul_comm r (r ^ n)]
  rw [hRec]
  exact mul_le_mul_of_nonneg_right hRatio (hNon n)

private theorem subfactorial_factorial_norm_summable (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C * (n.factorial : ℝ) ^ (1 / (2 : ℝ))) (r : ℝ≥0) :
    Summable (fun n => ‖a n / (n.factorial : ℂ)‖ * (r : ℝ) ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
    ((summable_pow_div_sqrt_factorial r.coe_nonneg).mul_left C)
  intro n
  rw [norm_div, Complex.norm_natCast]
  have hF : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hS : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.mpr hF
  have hRoot : Real.sqrt (n.factorial : ℝ) / (n.factorial : ℝ) =
      1 / Real.sqrt (n.factorial : ℝ) := by
    apply (div_eq_div_iff hF.ne' hS.ne').mpr
    rw [one_mul, ← pow_two, Real.sq_sqrt hF.le]
  calc
    ‖a n‖ / (n.factorial : ℝ) * (r : ℝ) ^ n ≤
        C * Real.sqrt (n.factorial : ℝ) / (n.factorial : ℝ) * (r : ℝ) ^ n := by
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha n) hF.le) (by positivity)
    _ = C * ((r : ℝ) ^ n * (Real.sqrt (n.factorial : ℝ) / (n.factorial : ℝ))) := by ring
    _ = C * ((r : ℝ) ^ n / Real.sqrt (n.factorial : ℝ)) := by rw [hRoot]; ring

/-- Uniform absolute convergence at every radius supplies the literal entire
power series, with no analyticity assumption on the actual sum. -/
theorem egf_hasFPowerSeriesOnBall_of_factorial_norm_summable (a : ℕ → ℂ)
    (ha : ∀ r : ℝ≥0, Summable (fun n => ‖a n / (n.factorial : ℂ)‖ * (r : ℝ) ^ n)) :
    HasFPowerSeriesOnBall (exponentialGeneratingFunction a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => a n / (n.factorial : ℂ))) 0 ⊤ := by
  let c (n : ℕ) := a n / (n.factorial : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hRadius : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa only [p, c, FormalMultilinearSeries.ofScalars_norm] using ha r
  refine ⟨by rw [hRadius], by simp, ?_⟩
  intro z _
  have hs : Summable (fun n : ℕ => a n * z ^ n / (n.factorial : ℂ)) := by
    apply Summable.of_norm_bounded _ (ha ‖z‖₊)
    intro n
    simp only [norm_div, norm_mul, norm_pow, coe_nnnorm]
    rw [div_mul_eq_mul_div]
  change HasSum (fun n => p n (fun _ => z)) (exponentialGeneratingFunction a (0 + z))
  rw [zero_add]
  convert hs.hasSum using 1
  funext n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact div_mul_eq_mul_div _ _ _

theorem subfactorial_egf_hasFPowerSeriesOnBall (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C * (n.factorial : ℝ) ^ (1 / (2 : ℝ))) :
    HasFPowerSeriesOnBall (exponentialGeneratingFunction a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => a n / (n.factorial : ℂ))) 0 ⊤ :=
  egf_hasFPowerSeriesOnBall_of_factorial_norm_summable a (subfactorial_factorial_norm_summable a C ha)

theorem geometric_egf_hasFPowerSeriesOnBall (a : ℕ → ℂ) (C : ℝ)
    (ha : ∀ n, ‖a n‖ ≤ C ^ (n + 1)) :
    HasFPowerSeriesOnBall (exponentialGeneratingFunction a)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => a n / (n.factorial : ℂ))) 0 ⊤ :=
  egf_hasFPowerSeriesOnBall_of_factorial_norm_summable a (stage41_geometric_factorial_norm_summable a C ha)

end EValuesFactorization
