import EValuesFactorization.TateDiskRestriction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite sets of affine candidates for the logarithmic Gauss norms of
centered Tate series on compact intervals strictly inside the unit disk. -/

noncomputable section

open Filter Polynomial UniformSpace.Completion
open scoped NNReal PowerSeries Topology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A nonzero Tate element attains its norm at a Taylor coefficient. -/
theorem exists_weighted_taylor_coeff_eq_norm {r : ℝ≥0} [Fact (0 < r)]
    (f : TateDisk K r) (hf : f ≠ 0) :
    ∃ n : ℕ, ‖PowerSeries.coeff K n (taylor r f)‖ * (r : ℝ) ^ n = ‖f‖ := by
  obtain ⟨P, hP⟩ := (denseRange_coe : DenseRange (fun p : GaussPolynomial K r =>
    (p : TateDisk K r))).exists_dist_lt f (norm_pos_iff.mpr hf)
  rw [dist_eq_norm] at hP
  have hNorm : ‖(P : TateDisk K r)‖ = ‖f‖ := by
    have hPr : ‖(P : TateDisk K r) - f‖ < ‖f‖ := by rwa [norm_sub_rev]
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hPr.ne
    rw [max_eq_right hPr.le, sub_add_cancel] at h
    exact h
  have hP₀ : (P : K[X]) ≠ 0 := by
    intro he
    have hZero : (P : TateDisk K r) = 0 := by
      rw [show P = 0 from he, UniformSpace.Completion.coe_zero]
    exact hf (norm_eq_zero.mp (hNorm.symm.trans (hZero ▸ norm_zero)))
  obtain ⟨n, -, hn⟩ := (P : K[X]).support.exists_mem_eq_sup
    (Polynomial.support_nonempty.mpr hP₀) (fun n => ‖(P : K[X]).coeff n‖₊ * r ^ n)
  have hCoeff : ‖(P : K[X]).coeff n‖ * (r : ℝ) ^ n = ‖f‖ := by
    rw [← hNorm, norm_coe]
    exact (congrArg NNReal.toReal hn).symm
  have hDiff : ‖PowerSeries.coeff K n (taylor r f) - (P : K[X]).coeff n‖ * (r : ℝ) ^ n < ‖f‖ := by
    have h := weighted_taylor_coeff_le r (f - (P : TateDisk K r)) n
    rw [map_sub, map_sub, coeff_taylor_coe] at h
    exact h.trans_lt hP
  have hStrict : ‖PowerSeries.coeff K n (taylor r f) - (P : K[X]).coeff n‖ < ‖(P : K[X]).coeff n‖ :=
    lt_of_not_ge fun h => (not_le_of_gt (hDiff.trans_eq hCoeff.symm))
      (mul_le_mul_of_nonneg_right h (pow_nonneg (NNReal.coe_nonneg r) n))
  have hEq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hStrict.ne
  rw [sub_add_cancel, max_eq_right hStrict.le] at hEq
  exact ⟨n, by rw [hEq, hCoeff]⟩

/-- The radius `exp x`, capped at one so the restriction exists for all `x`. -/
def unitDiskGaussRadius (x : ℝ) : ℝ≥0 := min (Real.exp x).toNNReal 1

theorem unitDiskGaussRadius_pos (x : ℝ) : 0 < unitDiskGaussRadius x :=
  lt_min (Real.toNNReal_pos.mpr (Real.exp_pos x)) zero_lt_one

theorem unitDiskGaussRadius_le_one (x : ℝ) : unitDiskGaussRadius x ≤ 1 := min_le_right _ _

theorem unitDiskGaussRadius_coe_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (unitDiskGaussRadius x : ℝ) = Real.exp x := by
  have h : (Real.exp x).toNNReal ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos x).le, NNReal.coe_one]
    exact Real.exp_le_one_iff.mpr hx
  rw [unitDiskGaussRadius, min_eq_left h, Real.coe_toNNReal _ (Real.exp_pos x).le]

variable [Fact (0 < (1 : ℝ≥0))]

/-- The norm of the concentric restriction of a centered unit-disk series. -/
def unitDiskGaussNorm (f : TateDisk K 1) (x : ℝ) : ℝ :=
  letI : Fact (0 < unitDiskGaussRadius x) := ⟨unitDiskGaussRadius_pos x⟩
  ‖restrict (unitDiskGaussRadius_le_one x) f‖

/-- The log of the concentric Gauss norm of a centered unit-disk series. -/
def logUnitDiskGaussNorm (f : TateDisk K 1) (x : ℝ) : ℝ := Real.log (unitDiskGaussNorm f x)

/-- A nonzero unit-disk series has a positive Gauss norm at each positive concentric radius. -/
theorem unitDiskGaussNorm_pos (f : TateDisk K 1) (hf : f ≠ 0) (x : ℝ) :
    0 < unitDiskGaussNorm f x := by
  letI : Fact (0 < unitDiskGaussRadius x) := ⟨unitDiskGaussRadius_pos x⟩
  change 0 < ‖restrict (unitDiskGaussRadius_le_one x) f‖
  apply norm_pos_iff.mpr
  intro hz
  apply hf
  apply taylor_injective (K := K) 1
  rw [← taylor_restrict (unitDiskGaussRadius_le_one x) f, hz, map_zero, map_zero]

/-- Only finitely many degrees are needed to express the log Gauss norm
throughout a closed log-radius interval with strictly negative upper endpoint. -/
theorem exists_logUnitDiskGaussNorm_affine_bound (f : TateDisk K 1) (hf : f ≠ 0)
    {a b : ℝ} (hb : b < 0) :
    ∃ N : ℕ, ∀ x ∈ Set.Icc a b, ∃ n < N, PowerSeries.coeff K n (taylor 1 f) ≠ 0 ∧
      logUnitDiskGaussNorm f x = Real.log ‖PowerSeries.coeff K n (taylor 1 f)‖ + (n : ℝ) * x := by
  let u := Real.exp b
  have hu : u < 1 := Real.exp_lt_one_iff.mpr hb
  obtain ⟨n₀, hn₀⟩ := exists_weighted_taylor_coeff_eq_norm f hf
  simp only [NNReal.coe_one, one_pow, mul_one] at hn₀
  let c := ‖PowerSeries.coeff K n₀ (taylor 1 f)‖ * (Real.exp a) ^ n₀
  have hc : 0 < c := by
    have h : 0 < ‖PowerSeries.coeff K n₀ (taylor 1 f)‖ := by
      rw [hn₀]
      exact norm_pos_iff.mpr hf
    exact mul_pos h (pow_pos (Real.exp_pos a) _)
  have hLim : Tendsto (fun n : ℕ => ‖f‖ * u ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos b).le hu).const_mul ‖f‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const hc)
  refine ⟨N, fun x hx => ?_⟩
  let s := unitDiskGaussRadius x
  letI : Fact (0 < s) := ⟨unitDiskGaussRadius_pos x⟩
  let g : TateDisk K s := restrict (unitDiskGaussRadius_le_one x) f
  have hs : (s : ℝ) = Real.exp x := unitDiskGaussRadius_coe_of_nonpos (hx.2.trans hb.le)
  have hTaylor : taylor s g = taylor 1 f := taylor_restrict _ _
  have hg : 0 < ‖g‖ := unitDiskGaussNorm_pos f hf x
  have hLower : c ≤ ‖g‖ := by
    have hCoeff := weighted_taylor_coeff_le s g n₀
    rw [hTaylor, hs] at hCoeff
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos a).le (Real.exp_le_exp.mpr hx.1) _) (norm_nonneg _)).trans hCoeff
  obtain ⟨n, hn⟩ := exists_weighted_taylor_coeff_eq_norm g (norm_pos_iff.mp hg)
  rw [hTaylor, hs] at hn
  have hSmall : n < N := by
    apply lt_of_not_ge
    intro hLarge
    have hUnit := weighted_taylor_coeff_le 1 f n
    simp only [NNReal.coe_one, one_pow, mul_one] at hUnit
    have hUpper := mul_le_mul hUnit
      (pow_le_pow_left₀ (Real.exp_pos x).le (Real.exp_le_exp.mpr hx.2) n)
      (pow_nonneg (Real.exp_pos x).le n) (norm_nonneg f)
    have hContra : ‖g‖ < c := hn.symm.trans_lt (hUpper.trans_lt (hN n hLarge))
    exact hContra.not_le hLower
  have hCoeffNe : PowerSeries.coeff K n (taylor 1 f) ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_mul] at hn
    exact hg.ne' hn.symm
  refine ⟨n, hSmall, hCoeffNe, ?_⟩
  change Real.log ‖g‖ = _
  rw [← hn, Real.log_mul (norm_ne_zero_iff.mpr hCoeffNe) (pow_ne_zero _ (Real.exp_pos x).ne'),
    Real.log_pow, Real.log_exp]

end EValuesFactorization.TateDisk
