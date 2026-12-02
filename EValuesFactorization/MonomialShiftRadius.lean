import EValuesFactorization.PowerSeriesGaugeRadius
import EValuesFactorization.RegularSingularShearing

/-! Finite shifts of the Taylor coefficients preserve their ordinary radius. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private theorem powerSeriesRadius_X_pow (m : ℕ) :
    powerSeriesRadius ((PowerSeries.X : K⟦X⟧) ^ m) = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
  apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
  rw [PowerSeries.coeff_X_pow, if_neg (by omega)]

/-- Multiplication by a coordinate power changes no convergence radius. -/
theorem powerSeriesRadius_mul_X_pow (Y : K⟦X⟧) (m : ℕ) :
    powerSeriesRadius (Y * PowerSeries.X ^ m) = powerSeriesRadius Y := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr hrY
    let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n Y)
    let G := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (Y * PowerSeries.X ^ m))
    obtain ⟨C, _, hC⟩ := G.norm_mul_pow_le_of_lt_radius hrY
    apply F.le_radius_of_bound (C / (r : ℝ) ^ m)
    intro n
    apply (le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr hr) _)).mpr
    rw [mul_assoc, ← pow_add, FormalMultilinearSeries.ofScalars_norm, ← PowerSeries.coeff_mul_X_pow Y m n]
    exact (by simpa only [G, FormalMultilinearSeries.ofScalars_norm] using hC (n + m))
  · have h := min_le_powerSeriesRadius_mul Y ((PowerSeries.X : K⟦X⟧) ^ m)
    rwa [powerSeriesRadius_X_pow, min_eq_left le_top] at h

/-- A diagonal monomial shear preserves the ordinary matrix radius. -/
theorem matrixPowerSeriesRadius_eq_of_diagonal_shear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℕ) (Y Z : Matrix ι ι K⟦X⟧)
    (h : diagonalPowerSeries k * Z = Y * diagonalPowerSeries k) :
    matrixPowerSeriesRadius Z = matrixPowerSeriesRadius Y := by
  have hEntry (i j : ι) : powerSeriesRadius (Z i j) = powerSeriesRadius (Y i j) := by
    have hC := congrArg (fun M : Matrix ι ι K⟦X⟧ => M i j) h
    simp only [diagonalPowerSeries, Matrix.diagonal_mul, Matrix.mul_diagonal] at hC
    rw [← powerSeriesRadius_mul_X_pow (Z i j) (k i), mul_comm, hC, powerSeriesRadius_mul_X_pow]
  simp only [matrixPowerSeriesRadius, hEntry]

end EValuesFactorization
