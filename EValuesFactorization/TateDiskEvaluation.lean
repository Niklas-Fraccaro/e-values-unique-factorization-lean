import EValuesFactorization.TateDiskTaylor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecificLimits.Normed

/-! Continuous evaluation at points strictly inside a closed Tate disk. -/

noncomputable section

open Filter Polynomial
open scoped NNReal ENNReal PowerSeries Topology

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

private theorem norm_taylor_term_le (a : TateDisk K r) (x : K) (n : ℕ) :
    ‖PowerSeries.coeff K n (taylor r a) * x ^ n‖ ≤ ‖a‖ * (‖x‖ / (r : ℝ)) ^ n := by
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr Fact.out
  rw [_root_.norm_mul, norm_pow, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hr n)).mpr
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (weighted_taylor_coeff_le r a n) (pow_nonneg (norm_nonneg _) _)

private theorem summable_norm_taylor_term (a : TateDisk K r) {x : K} (hx : ‖x‖ < (r : ℝ)) :
    Summable fun n : ℕ => ‖PowerSeries.coeff K n (taylor r a) * x ^ n‖ :=
  ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) r.coe_nonneg)
    ((div_lt_one (NNReal.coe_pos.mpr Fact.out)).mpr hx)).mul_left ‖a‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) (norm_taylor_term_le a x)

private def evalTaylorLinear (x : K) (hx : ‖x‖ < (r : ℝ)) : TateDisk K r →ₗ[K] K where
  toFun := fun a => ∑' n, PowerSeries.coeff K n (taylor r a) * x ^ n
  map_add' a b := by
    change (∑' n, PowerSeries.coeff K n (taylor r (a + b)) * x ^ n) = _
    simp only [map_add, add_mul]
    exact (summable_norm_taylor_term a hx).of_norm.tsum_add (summable_norm_taylor_term b hx).of_norm
  map_smul' c a := by
    change (∑' n, PowerSeries.coeff K n (taylor r (c • a)) * x ^ n) =
      c * ∑' n, PowerSeries.coeff K n (taylor r a) * x ^ n
    simp only [Algebra.smul_def c a, map_mul, taylor_algebraMap, PowerSeries.coeff_C_mul,
      mul_assoc, tsum_mul_left]

/-- Evaluating the Taylor series at a point in the interior is continuous
for the completed Gauss norm. -/
def evalTaylorAt (x : K) (hx : ‖x‖ < (r : ℝ)) : TateDisk K r →L[K] K :=
  (evalTaylorLinear x hx).mkContinuous (1 - ‖x‖ / (r : ℝ))⁻¹ (fun a => by
    have hq₀ : 0 ≤ ‖x‖ / (r : ℝ) := div_nonneg (norm_nonneg _) r.coe_nonneg
    have hq₁ : ‖x‖ / (r : ℝ) < 1 := (div_lt_one (NNReal.coe_pos.mpr Fact.out)).mpr hx
    change ‖∑' n, PowerSeries.coeff K n (taylor r a) * x ^ n‖ ≤
      (1 - ‖x‖ / (r : ℝ))⁻¹ * ‖a‖
    refine (norm_tsum_le_tsum_norm (summable_norm_taylor_term a hx)).trans ?_
    calc
      (∑' n, ‖PowerSeries.coeff K n (taylor r a) * x ^ n‖) ≤
          ∑' n, ‖a‖ * (‖x‖ / (r : ℝ)) ^ n :=
        (summable_norm_taylor_term a hx).tsum_le_tsum (norm_taylor_term_le a x)
          ((summable_geometric_of_lt_one hq₀ hq₁).mul_left ‖a‖)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, mul_comm])

theorem evalTaylorAt_apply (x : K) (hx : ‖x‖ < (r : ℝ)) (a : TateDisk K r) :
    evalTaylorAt x hx a = ∑' n, PowerSeries.coeff K n (taylor r a) * x ^ n := rfl

@[simp] theorem evalTaylorAt_coe (x : K) (hx : ‖x‖ < (r : ℝ)) (P : GaussPolynomial K r) :
    evalTaylorAt x hx (P : TateDisk K r) = (P : K[X]).eval x := by
  rw [evalTaylorAt_apply]
  simp only [coeff_taylor_coe]
  rw [tsum_eq_sum (s := (P : K[X]).support), Polynomial.eval_eq_sum]
  · rfl
  · intro n hn
    simp only [Polynomial.not_mem_support_iff.mp hn, zero_mul]

@[simp] theorem evalTaylorAt_algebraMap (x : K) (hx : ‖x‖ < (r : ℝ)) (c : K) :
    evalTaylorAt x hx (algebraMap K (TateDisk K r) c) = c := by
  let P : GaussPolynomial K r := Polynomial.C c
  change evalTaylorAt x hx (P : TateDisk K r) = c
  rw [evalTaylorAt_coe]
  exact Polynomial.eval_C

set_option maxHeartbeats 800000 in
/-- Vanishing along a sequence of interior nonzero points accumulating at the
center forces an element of the completed disk to vanish. -/
theorem eq_zero_of_evalTaylorAt_eq_zero_of_tendsto
    (a : TateDisk K r) (x : ℕ → K) (hx : ∀ n, ‖x n‖ < (r : ℝ))
    (hT : Tendsto x atTop (𝓝[≠] (0 : K)))
    (hZero : ∀ n, evalTaylorAt (x n) (hx n) a = 0) : a = 0 := by
  classical
  let c (n : ℕ) := PowerSeries.coeff K n (taylor r a)
  let P := FormalMultilinearSeries.ofScalars K c
  let F (z : K) := ∑' n, c n * z ^ n
  have hr : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr Fact.out
  have hP : (r : ℝ≥0∞) ≤ P.radius := P.le_radius_of_bound ‖a‖ (fun n => by
    change ‖FormalMultilinearSeries.ofScalars K c n‖ * (r : ℝ) ^ n ≤ ‖a‖
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact weighted_taylor_coeff_le r a n)
  have hAnalytic : HasFPowerSeriesAt F P (0 : K) := by
    have h := (P.hasFPowerSeriesOnBall (hr.trans_le hP)).hasFPowerSeriesAt
    change HasFPowerSeriesAt (FormalMultilinearSeries.ofScalarsSum c) P (0 : K) at h
    simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul, F] using h
  by_contra ha
  have hNe : P ≠ 0 := by
    intro h
    apply ha
    apply taylor_injective r
    rw [map_zero]
    ext n
    have hn := congrArg (fun Q : FormalMultilinearSeries K K K => Q n (fun _ => 1)) h
    simpa only [P, c, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
      mul_one, Pi.zero_apply, ContinuousMultilinearMap.zero_apply, map_zero] using hn
  have hh := hT.eventually (hAnalytic.locally_ne_zero hNe)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  exact hN N le_rfl (hZero N)

end EValuesFactorization.TateDisk
