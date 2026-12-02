import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The exact p-adic radius factor for factorial normalization. -/

noncomputable section

open Filter
open scoped Topology NNReal ENNReal

namespace EValuesFactorization

private theorem digits_sum_le_length_mul {p : ℕ} (hp : 1 < p) (n : ℕ) :
    (p.digits n).sum ≤ (p.digits n).length * p := by
  simpa only [nsmul_eq_mul] using
    List.sum_le_card_nsmul (p.digits n) p (fun j hj => (Nat.digits_lt_base hp hj).le)

private theorem tendsto_digitSum_div (p : ℕ) (hp : 1 < p) :
    Tendsto (fun n : ℕ => ((p.digits n).sum : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0))
  have hUpper : Tendsto
      (fun n : ℕ => (p : ℝ) * (Real.log (n : ℝ) / Real.log (p : ℝ) + 1) / (n : ℝ))
      atTop (𝓝 0) := by
    have h := ((hlog.div_const (Real.log (p : ℝ))).add hinv).const_mul (p : ℝ)
    have hzero : (p : ℝ) * (0 / Real.log (p : ℝ) + 0) = 0 := by simp
    rw [hzero] at h
    refine h.congr fun n => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hpPos : (0 : ℝ) < p := zero_lt_one.trans hpR
    have hlogBound : (Nat.log p n : ℝ) ≤ Real.log (n : ℝ) / Real.log (p : ℝ) := by
      apply (le_div_iff₀ (Real.log_pos hpR)).mpr
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hpPos _) (by exact_mod_cast Nat.pow_log_le_self p hn.ne')
    have hLength : ((p.digits n).length : ℝ) = (Nat.log p n : ℝ) + 1 := by
      rw [Nat.digits_len p n hp hn.ne', Nat.cast_add, Nat.cast_one]
    have hSum : ((p.digits n).sum : ℝ) ≤ ((p.digits n).length : ℝ) * (p : ℝ) := by
      exact_mod_cast digits_sum_le_length_mul hp n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    rw [hLength] at hSum
    rw [mul_comm (p : ℝ)]
    exact hSum.trans (mul_le_mul_of_nonneg_right (add_le_add_right hlogBound 1) hpPos.le)

/-- Legendre's digit-sum formula gives the linear asymptotic of the
p-adic valuation of factorial. -/
theorem tendsto_padicValNat_factorial_div (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (padicValNat p n.factorial : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 / ((p : ℝ) - 1))) := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hOne.sub (tendsto_digitSum_div p hp.one_lt)).div_const ((p : ℝ) - 1)
  have hLimit : ((1 : ℝ) - 0) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1) := by simp
  rw [hLimit] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hLeg := congrArg (fun m : ℕ => (m : ℝ)) (sub_one_mul_padicValNat_factorial (p := p) n)
  simp only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le p n)] at hLeg
  change (1 - ((p.digits n).sum : ℝ) / (n : ℝ)) / ((p : ℝ) - 1) =
    (padicValNat p n.factorial : ℝ) / (n : ℝ)
  rw [show 1 - ((p.digits n).sum : ℝ) / (n : ℝ) =
    ((n : ℝ) - (p.digits n).sum) / (n : ℝ) by rw [sub_div, div_self hnR], ← hLeg]
  calc
    _ = ((padicValNat p n.factorial : ℝ) / (n : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 1)) := by ring
    _ = _ := by rw [div_self (sub_pos.mpr hpR).ne', mul_one]

/-- The factor multiplying an ordinary radius after division by factorial. -/
def padicFactorialRadius (p : ℕ) : ℝ≥0 := (p : ℝ≥0) ^ (-(1 / ((p : ℝ) - 1)))

theorem padicFactorialRadius_pos (p : ℕ) [Fact p.Prime] :
    0 < padicFactorialRadius p := by
  have hp : p.Prime := Fact.out
  exact NNReal.rpow_pos (by exact_mod_cast hp.pos)

/-- The real nth root of the p-adic norm of n! tends to the exact radius factor. -/
theorem tendsto_norm_factorial_rpow_padic (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => ‖(n.factorial : ℚ_[p])‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (padicFactorialRadius p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hCont := (Real.continuous_const_rpow hpR.ne').tendsto (-(1 / ((p : ℝ) - 1)))
  have h := hCont.comp (tendsto_padicValNat_factorial_div p).neg
  have hEq : (padicFactorialRadius p : ℝ) = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    simp only [padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast]
  rw [hEq]
  refine h.congr fun n => ?_
  have hNorm := Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast] at hNorm
  change (p : ℝ) ^ (-((padicValNat p n.factorial : ℝ) / (n : ℝ))) =
    ‖(n.factorial : ℚ_[p])‖ ^ (1 / (n : ℝ))
  rw [hNorm, ← Real.rpow_intCast_mul hpR.le]
  simp only [Int.cast_neg, Int.cast_natCast]
  congr 1
  ring

section Radius

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

private theorem norm_factorial_cast (n : ℕ) : ‖(n.factorial : K)‖ = ‖(n.factorial : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

omit [NormedAlgebra ℚ_[p] K] in
private theorem nnnorm_scalarSeries (a : ℕ → K) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars K a n‖₊ = ‖a n‖₊ :=
  NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm K a n)

/-- Division of all coefficients by factorial multiplies the exact radius by
the p-adic factorial factor. This includes zero and infinite radii. -/
theorem radius_factorial_normalization_padic (a : ℕ → K) :
    (FormalMultilinearSeries.ofScalars K (fun n => a n / (n.factorial : K))).radius =
      (padicFactorialRadius p : ℝ≥0∞) * (FormalMultilinearSeries.ofScalars K a).radius := by
  let u (n : ℕ) : ℝ≥0∞ := (‖(n.factorial : K)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0)
  let v (n : ℕ) : ℝ≥0∞ := 1 / (‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0)
  have hu : Tendsto u atTop (𝓝 (padicFactorialRadius p : ℝ≥0∞)) := by
    apply ENNReal.tendsto_coe.mpr
    have hReal : Tendsto
        (fun n : ℕ => ((‖(n.factorial : K)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ))
        atTop (𝓝 (padicFactorialRadius p : ℝ)) := by
      simpa only [NNReal.coe_rpow, coe_nnnorm, norm_factorial_cast p K]
        using tendsto_norm_factorial_rpow_padic p
    exact NNReal.tendsto_coe.mp hReal
  have hPoint (n : ℕ) : (1 / (‖a n / (n.factorial : K)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) =
      u n * v n := by
    have hFact : (n.factorial : K) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ_[p] K), map_ne_zero]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hNormPos : 0 < ‖(n.factorial : K)‖₊ := by
      change 0 < ‖(n.factorial : K)‖
      exact norm_pos_iff.mpr hFact
    have hRoot : (‖(n.factorial : K)‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) ≠ 0 :=
      (NNReal.rpow_pos hNormPos).ne'
    rw [nnnorm_div, NNReal.div_rpow, ENNReal.coe_div hRoot, one_div,
      ENNReal.inv_div (Or.inl ENNReal.coe_ne_top) (Or.inl (ENNReal.coe_ne_zero.mpr hRoot)),
      div_eq_mul_inv]
    simp only [u, v, one_div]
  rw [FormalMultilinearSeries.radius_eq_liminf, FormalMultilinearSeries.radius_eq_liminf]
  simp only [nnnorm_scalarSeries, hPoint]
  change liminf (u * v) atTop = (padicFactorialRadius p : ℝ≥0∞) * liminf v atTop
  apply le_antisymm
  · have hNonzero : limsup u atTop ≠ 0 := by
      rw [hu.limsup_eq]
      exact ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne'
    have hFinite : limsup u atTop ≠ ⊤ := by
      rw [hu.limsup_eq]
      exact ENNReal.coe_ne_top
    exact (ENNReal.liminf_mul_le (u := u) (v := v) (Or.inl hNonzero) (Or.inl hFinite)).trans_eq
      (congrArg (fun x => x * liminf v atTop) hu.limsup_eq)
  · rw [← hu.liminf_eq]
    exact ENNReal.le_liminf_mul

end Radius

end EValuesFactorization
