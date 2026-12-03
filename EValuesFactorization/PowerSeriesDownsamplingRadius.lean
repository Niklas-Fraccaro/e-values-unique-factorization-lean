import EValuesFactorization.FormalPowerDownsampling
import EValuesFactorization.PowerSeriesGaugeRadius
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The exact ordinary convergence radius under a positive power substitution. -/

noncomputable section

open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K]

private theorem pow_le_radius_downsample {s : ℝ≥0} (f : K⟦X⟧) (m : ℕ)
    (hs : (s : ℝ≥0∞) < powerSeriesRadius f) :
    ((s ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius (downsamplePowerSeries m f) := by
  let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)
  obtain ⟨C, _, hC⟩ := F.norm_mul_pow_le_of_lt_radius hs
  apply (FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (downsamplePowerSeries m f))).le_radius_of_bound C
  intro n
  simpa only [F, FormalMultilinearSeries.ofScalars_norm, coeff_downsamplePowerSeries,
    NNReal.coe_pow, ← pow_mul] using hC (m * n)

private theorem le_radius_of_downsample {s : ℝ≥0} (f : K⟦X⟧) (m : ℕ)
    (hs : ((s ^ m : ℝ≥0) : ℝ≥0∞) < powerSeriesRadius (downsamplePowerSeries m f))
    (hsupport : ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n f = 0) :
    (s : ℝ≥0∞) ≤ powerSeriesRadius f := by
  obtain ⟨C, hC₀, hC⟩ :=
    (FormalMultilinearSeries.ofScalars K
      (fun n => PowerSeries.coeff K n (downsamplePowerSeries m f))).norm_mul_pow_le_of_lt_radius hs
  apply (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)).le_radius_of_bound C
  intro n
  by_cases hn : m ∣ n
  · obtain ⟨j, rfl⟩ := hn
    simpa only [FormalMultilinearSeries.ofScalars_norm, coeff_downsamplePowerSeries,
      NNReal.coe_pow, ← pow_mul] using hC j
  · simpa only [FormalMultilinearSeries.ofScalars_norm, hsupport n hn, norm_zero, zero_mul] using hC₀.le

private theorem exists_nnreal_pow_eq {m : ℕ} (hm : 0 < m) (s : ℝ≥0) : ∃ t : ℝ≥0, t ^ m = s := by
  refine ⟨s ^ (m : ℝ)⁻¹, ?_⟩
  rw [← NNReal.rpow_mul_natCast, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), NNReal.rpow_one]

/-- Keeping only the coefficients in degrees divisible by `m` raises the
lower bound for the convergence radius to its `m`th power. -/
theorem powerSeriesRadius_pow_le_downsample {m : ℕ} (hm : 0 < m) (f : K⟦X⟧) :
    powerSeriesRadius f ^ m ≤ powerSeriesRadius (downsamplePowerSeries m f) := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  obtain ⟨t, rfl⟩ := exists_nnreal_pow_eq hm s
  have ht : (t : ℝ≥0∞) < powerSeriesRadius f := by
    apply lt_of_not_ge
    intro h
    apply (not_le_of_gt hs)
    rw [ENNReal.coe_pow]
    exact pow_le_pow_left₀ (zero_le _) h _
  exact pow_le_radius_downsample f m ht

/-- For a series supported in multiples of the positive degree `m`, the
downsampled radius is the `m`th power of its radius, including zero and infinity. -/
theorem powerSeriesRadius_downsample_of_support {m : ℕ} (hm : 0 < m) (f : K⟦X⟧)
    (hsupport : ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n f = 0) :
    powerSeriesRadius (downsamplePowerSeries m f) = powerSeriesRadius f ^ m := by
  refine le_antisymm ?_ (powerSeriesRadius_pow_le_downsample hm f)
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  obtain ⟨t, rfl⟩ := exists_nnreal_pow_eq hm s
  rw [ENNReal.coe_pow]
  exact pow_le_pow_left₀ (zero_le _) (le_radius_of_downsample f m hs hsupport) _

end EValuesFactorization
