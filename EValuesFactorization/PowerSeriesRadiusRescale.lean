import EValuesFactorization.PowerSeriesGaugeRadius

/-! A change of variable scales ordinary convergence radii. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K]

private theorem div_le_powerSeriesRadius_rescale {c : K} (hc : c ≠ 0) (f : K⟦X⟧) :
    powerSeriesRadius f / (‖c‖₊ : ℝ≥0∞) ≤ powerSeriesRadius (PowerSeries.rescale c f) := by
  have h₀ : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by exact_mod_cast nnnorm_ne_zero_iff.mpr hc
  apply ENNReal.le_of_forall_nnreal_lt
  intro s hs
  have hs' : ((s * ‖c‖₊ : ℝ≥0) : ℝ≥0∞) < powerSeriesRadius f := by
    rw [ENNReal.coe_mul]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl h₀) (Or.inl ENNReal.coe_ne_top)).mp hs
  let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)
  let G := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (PowerSeries.rescale c f))
  obtain ⟨C, _, hC⟩ := F.norm_mul_pow_le_of_lt_radius hs'
  apply G.le_radius_of_bound C
  intro n
  have h : ‖G n‖ * (s : ℝ) ^ n = ‖F n‖ * ((s * ‖c‖₊ : ℝ≥0) : ℝ) ^ n := by
    simp only [F, G, FormalMultilinearSeries.ofScalars_norm, PowerSeries.coeff_rescale,
      norm_mul, norm_pow, NNReal.coe_mul, coe_nnnorm, mul_pow]
    ring
  exact h.le.trans (hC n)

/-- Substituting `cX` divides the ordinary radius by the norm of `c`. -/
theorem powerSeriesRadius_rescale {c : K} (hc : c ≠ 0) (f : K⟦X⟧) :
    powerSeriesRadius (PowerSeries.rescale c f) = powerSeriesRadius f / (‖c‖₊ : ℝ≥0∞) := by
  apply le_antisymm _ (div_le_powerSeriesRadius_rescale hc f)
  have h := div_le_powerSeriesRadius_rescale (inv_ne_zero hc) (PowerSeries.rescale c f)
  rw [PowerSeries.rescale_rescale, mul_inv_cancel₀ hc, PowerSeries.rescale_one, RingHom.id_apply,
    nnnorm_inv, ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hc), div_eq_mul_inv, inv_inv] at h
  have h₀ : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by exact_mod_cast nnnorm_ne_zero_iff.mpr hc
  exact (ENNReal.le_div_iff_mul_le (Or.inl h₀) (Or.inl ENNReal.coe_ne_top)).mpr h

/-- The change of scale preserves the single common radius formula for
an entire matrix. -/
theorem matrixPowerSeriesRadius_rescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : K} (hc : c ≠ 0) (Y : Matrix ι ι K⟦X⟧) :
    matrixPowerSeriesRadius ((PowerSeries.rescale c).mapMatrix Y) =
      matrixPowerSeriesRadius Y / (‖c‖₊ : ℝ≥0∞) := by
  classical
  have h₀ : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by exact_mod_cast nnnorm_ne_zero_iff.mpr hc
  have hdiv {a b : ℝ≥0∞} : a ≤ b / (‖c‖₊ : ℝ≥0∞) ↔ a * (‖c‖₊ : ℝ≥0∞) ≤ b :=
    ENNReal.le_div_iff_mul_le (Or.inl h₀) (Or.inl ENNReal.coe_ne_top)
  let Z := (PowerSeries.rescale c).mapMatrix Y
  have h (i j : ι) : powerSeriesRadius (Z i j) = powerSeriesRadius (Y i j) / (‖c‖₊ : ℝ≥0∞) :=
    powerSeriesRadius_rescale hc (Y i j)
  change matrixPowerSeriesRadius Z = _
  apply le_antisymm
  · apply hdiv.mpr
    refine le_iInf fun i => le_iInf fun j => hdiv.mp ?_
    rw [← h]
    exact matrixPowerSeriesRadius_le_entry Z i j
  · refine le_iInf fun i => le_iInf fun j => ?_
    rw [h]
    exact ENNReal.div_le_div_right (matrixPowerSeriesRadius_le_entry Y i j) _

end EValuesFactorization
