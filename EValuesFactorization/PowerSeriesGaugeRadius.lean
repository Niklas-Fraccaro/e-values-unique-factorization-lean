import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Cauchy products and analytic gauge invariance of truncated power-series radii. -/

noncomputable section

open scoped PowerSeries Topology NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K]

private def scalarSeries (f : K⟦X⟧) : FormalMultilinearSeries K K K :=
  FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)

/-- The ordinary radius of the scalar expansion at the series center. -/
def powerSeriesRadius (f : K⟦X⟧) : ℝ≥0∞ := (scalarSeries f).radius

private theorem scalarSeries_nnnorm (f : K⟦X⟧) (n : ℕ) :
    ‖scalarSeries f n‖₊ = ‖PowerSeries.coeff K n f‖₊ :=
  NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm K _ n)

@[simp] theorem powerSeriesRadius_zero : powerSeriesRadius (0 : K⟦X⟧) = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  exact Filter.Eventually.of_forall fun n => FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero K
    (map_zero (PowerSeries.coeff K n))

theorem min_le_powerSeriesRadius_add (f g : K⟦X⟧) :
    min (powerSeriesRadius f) (powerSeriesRadius g) ≤ powerSeriesRadius (f + g) := by
  have hadd : scalarSeries (f + g) = scalarSeries f + scalarSeries g := by
    calc
      _ = FormalMultilinearSeries.ofScalars K
          ((fun n => PowerSeries.coeff K n f) + (fun n => PowerSeries.coeff K n g)) :=
        congrArg (FormalMultilinearSeries.ofScalars K) (funext fun n => map_add (PowerSeries.coeff K n) f g)
      _ = _ := FormalMultilinearSeries.ofScalars_add K _ _
  unfold powerSeriesRadius
  rw [hadd]
  exact FormalMultilinearSeries.min_radius_le_radius_add _ _

theorem le_powerSeriesRadius_sum {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧)
    (ρ : ℝ≥0∞) (hf : ∀ i ∈ s, ρ ≤ powerSeriesRadius (f i)) :
    ρ ≤ powerSeriesRadius (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (le_min (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j ?_)).trans
      (min_le_powerSeriesRadius_add _ _)
    exact Finset.mem_insert_of_mem hj

variable [IsUltrametricDist K]

private theorem weighted_nnnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → K)
    (w M : ℝ≥0) (h : ∀ j ∈ s, ‖f j‖₊ * w ≤ M) :
    ‖∑ j ∈ s, f j‖₊ * w ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (mul_le_mul' (IsUltrametricDist.nnnorm_add_le_max _ _) le_rfl).trans
    rw [max_mul_of_nonneg _ _ (zero_le _)]
    exact max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The nonarchimedean Cauchy product preserves every common lower bound on
the ordinary radii of the two series. -/
theorem min_le_powerSeriesRadius_mul (f g : K⟦X⟧) :
    min (powerSeriesRadius f) (powerSeriesRadius g) ≤ powerSeriesRadius (f * g) := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have h₁ : (r : ℝ≥0∞) < (scalarSeries f).radius := (lt_min_iff.mp hr).1
  have h₂ : (r : ℝ≥0∞) < (scalarSeries g).radius := (lt_min_iff.mp hr).2
  obtain ⟨A, _, hA⟩ := (scalarSeries f).nnnorm_mul_pow_le_of_lt_radius h₁
  obtain ⟨B, _, hB⟩ := (scalarSeries g).nnnorm_mul_pow_le_of_lt_radius h₂
  apply (scalarSeries (f * g)).le_radius_of_bound_nnreal (A * B)
  intro n
  rw [scalarSeries_nnnorm, PowerSeries.coeff_mul]
  apply weighted_nnnorm_sum_le
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, pow_add, nnnorm_mul, mul_mul_mul_comm,
    ← scalarSeries_nnnorm f, ← scalarSeries_nnnorm g]
  exact mul_le_mul' (hA ij.1) (hB ij.2)

/-- A nonzero dominant constant term gives the inverse coefficient bound
at the same weight. -/
theorem powerSeries_inv_weightedCoeff_le_of_dominantConstant (f : K⟦X⟧) (r : ℝ≥0)
    (h0 : PowerSeries.constantCoeff K f ≠ 0)
    (hf : ∀ n : ℕ, ‖PowerSeries.coeff K n f‖₊ * r ^ n ≤ ‖PowerSeries.constantCoeff K f‖₊) :
    ∀ n : ℕ, ‖PowerSeries.coeff K n f⁻¹‖₊ * r ^ n ≤ ‖PowerSeries.constantCoeff K f‖₊⁻¹ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [PowerSeries.coeff_inv, nnnorm_inv]
    · rw [PowerSeries.coeff_inv, if_neg hn, nnnorm_mul, nnnorm_neg, nnnorm_inv, mul_assoc]
      apply mul_le_of_le_one_right (zero_le _)
      apply weighted_nnnorm_sum_le
      intro ij hij
      by_cases hj : ij.2 < n
      · rw [if_pos hj, ← Finset.mem_antidiagonal.mp hij, pow_add, nnnorm_mul, mul_mul_mul_comm]
        have hNe : ‖PowerSeries.constantCoeff K f‖₊ ≠ 0 := nnnorm_eq_zero.not.mpr h0
        exact (mul_le_mul' (hf ij.1) (ih ij.2 hj)).trans_eq (mul_inv_cancel₀ hNe)
      · simp [hj]

/-- The inverse converges throughout the disk on which the constant term
dominates the weighted coefficients. -/
theorem le_powerSeriesRadius_inv_of_dominantConstant (f : K⟦X⟧) (r : ℝ≥0)
    (h0 : PowerSeries.constantCoeff K f ≠ 0)
    (hf : ∀ n : ℕ, ‖PowerSeries.coeff K n f‖₊ * r ^ n ≤ ‖PowerSeries.constantCoeff K f‖₊) :
    (r : ℝ≥0∞) ≤ powerSeriesRadius f⁻¹ := by
  apply (scalarSeries f⁻¹).le_radius_of_bound_nnreal (‖PowerSeries.constantCoeff K f‖₊⁻¹)
  intro n
  rw [scalarSeries_nnnorm]
  exact powerSeries_inv_weightedCoeff_le_of_dominantConstant f r h0 hf n

variable {ι : Type*} [Fintype ι]

/-- The radius common to the entries of a matrix of scalar power series. -/
def matrixPowerSeriesRadius (Y : Matrix ι ι K⟦X⟧) : ℝ≥0∞ :=
  ⨅ i, ⨅ j, powerSeriesRadius (Y i j)

omit [IsUltrametricDist K] [Fintype ι] in
theorem matrixPowerSeriesRadius_le_entry (Y : Matrix ι ι K⟦X⟧) (i j : ι) :
    matrixPowerSeriesRadius Y ≤ powerSeriesRadius (Y i j) :=
  (iInf_le (fun i => ⨅ j, powerSeriesRadius (Y i j)) i).trans (iInf_le _ j)

theorem min_le_matrixPowerSeriesRadius_mul (Y Z : Matrix ι ι K⟦X⟧) :
    min (matrixPowerSeriesRadius Y) (matrixPowerSeriesRadius Z) ≤ matrixPowerSeriesRadius (Y * Z) := by
  refine le_iInf fun i => le_iInf fun j => ?_
  rw [Matrix.mul_apply]
  apply le_powerSeriesRadius_sum
  intro k _
  exact ((le_min ((min_le_left _ _).trans (matrixPowerSeriesRadius_le_entry Y i k))
    ((min_le_right _ _).trans (matrixPowerSeriesRadius_le_entry Z k j)))).trans
      (min_le_powerSeriesRadius_mul _ _)

private theorem truncate_matrixPowerSeriesRadius_le_of_mul (ρ : ℝ≥0∞)
    (P Y Q : Matrix ι ι K⟦X⟧) (hP : ρ ≤ matrixPowerSeriesRadius P)
    (hQ : ρ ≤ matrixPowerSeriesRadius Q) :
    min ρ (matrixPowerSeriesRadius Y) ≤ min ρ (matrixPowerSeriesRadius (P * Y * Q)) := by
  refine le_min (min_le_left _ _) ?_
  apply le_trans _ (min_le_matrixPowerSeriesRadius_mul _ _)
  apply le_min
  · apply le_trans _ (min_le_matrixPowerSeriesRadius_mul _ _)
    exact le_min ((min_le_left _ _).trans hP) (min_le_right _ _)
  · exact (min_le_left _ _).trans hQ

/-- Invertible analytic gauges, on either side, preserve the matrix radius
truncated at a common lower bound for the gauges and their inverses. -/
theorem truncate_matrixPowerSeriesRadius_eq_of_gauge [DecidableEq ι]
    (ρ : ℝ≥0∞) (P Q : (Matrix ι ι K⟦X⟧)ˣ) (Y : Matrix ι ι K⟦X⟧)
    (hP : ρ ≤ matrixPowerSeriesRadius (P : Matrix ι ι K⟦X⟧))
    (hPinv : ρ ≤ matrixPowerSeriesRadius (↑(P⁻¹) : Matrix ι ι K⟦X⟧))
    (hQ : ρ ≤ matrixPowerSeriesRadius (Q : Matrix ι ι K⟦X⟧))
    (hQinv : ρ ≤ matrixPowerSeriesRadius (↑(Q⁻¹) : Matrix ι ι K⟦X⟧)) :
    min ρ (matrixPowerSeriesRadius ((P : Matrix ι ι K⟦X⟧) * Y * (Q : Matrix ι ι K⟦X⟧))) =
      min ρ (matrixPowerSeriesRadius Y) := by
  refine le_antisymm ?_ (truncate_matrixPowerSeriesRadius_le_of_mul ρ (P : Matrix ι ι K⟦X⟧) Y
    (Q : Matrix ι ι K⟦X⟧) hP hQ)
  have hUndo : (↑(P⁻¹) : Matrix ι ι K⟦X⟧) *
      ((P : Matrix ι ι K⟦X⟧) * Y * (Q : Matrix ι ι K⟦X⟧)) *
      (↑(Q⁻¹) : Matrix ι ι K⟦X⟧) = Y := by
    calc
      _ = ((↑(P⁻¹) : Matrix ι ι K⟦X⟧) * (P : Matrix ι ι K⟦X⟧)) * Y *
          ((Q : Matrix ι ι K⟦X⟧) * (↑(Q⁻¹) : Matrix ι ι K⟦X⟧)) := by simp only [mul_assoc]
      _ = _ := by rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
  have hBack := truncate_matrixPowerSeriesRadius_le_of_mul ρ (↑(P⁻¹) : Matrix ι ι K⟦X⟧)
    ((P : Matrix ι ι K⟦X⟧) * Y * (Q : Matrix ι ι K⟦X⟧)) (↑(Q⁻¹) : Matrix ι ι K⟦X⟧) hPinv hQinv
  rw [hUndo] at hBack
  exact hBack

end EValuesFactorization
