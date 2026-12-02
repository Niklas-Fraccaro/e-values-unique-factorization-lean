import EValuesFactorization.LogGaussNorm
import Mathlib.Analysis.Analytic.OfScalars

/-! Concavity of the capped radius of a scalar series at the Gauss norm. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

private theorem gaussExp_pos (x : ℝ) : 0 < (Real.exp x).toNNReal :=
  Real.toNNReal_pos.mpr (Real.exp_pos x)

private abbrev GaussFieldAt (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (x : ℝ) :=
  GaussRationalField K (gaussExp_pos x)

private def gaussScalarSeries (c : ℕ → RatFunc K) (x : ℝ) :
    FormalMultilinearSeries (GaussFieldAt K x) (GaussFieldAt K x) (GaussFieldAt K x) :=
  FormalMultilinearSeries.ofScalars (GaussFieldAt K x) (fun n => (c n : GaussFieldAt K x))

private theorem norm_gaussScalarSeries (c : ℕ → RatFunc K) (x : ℝ) (n : ℕ) :
    ‖gaussScalarSeries c x n‖ = gaussRationalNNNorm (gaussExp_pos x) (c n) :=
  FormalMultilinearSeries.ofScalars_norm (GaussFieldAt K x) _ n

private theorem norm_gaussScalarSeries_pos (c : ℕ → RatFunc K) (x : ℝ) (n : ℕ) (h : c n ≠ 0) :
    0 < ‖gaussScalarSeries c x n‖ := by
  rw [norm_gaussScalarSeries]
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr h))

/-- The ordinary radius of the rational coefficient sequence in the normed
Gauss field, truncated at the Gauss radius `exp x`. -/
def gaussSeriesCappedRadius (c : ℕ → RatFunc K) (x : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.exp x)) (gaussScalarSeries c x).radius

private theorem gaussSeriesCappedRadius_ne_top (c : ℕ → RatFunc K) (x : ℝ) :
    gaussSeriesCappedRadius c x ≠ ⊤ :=
  ne_of_lt ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)

private theorem log_gaussSeriesCappedRadius_le (c : ℕ → RatFunc K) (x : ℝ)
    (h : 0 < gaussSeriesCappedRadius c x) :
    Real.log (gaussSeriesCappedRadius c x).toReal ≤ x := by
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (show gaussSeriesCappedRadius c x ≤ ENNReal.ofReal (Real.exp x) from min_le_left _ _)
  rw [ENNReal.toReal_ofReal (Real.exp_pos x).le] at hr
  have hReal := ENNReal.toReal_pos_iff.mpr ⟨h, (gaussSeriesCappedRadius_ne_top c x).lt_top⟩
  exact ((Real.log_le_log_iff hReal (Real.exp_pos x)).mpr hr).trans_eq (Real.log_exp x)

private theorem log_mul_exp_pow {a : ℝ} (ha : 0 < a) (x : ℝ) (n : ℕ) :
    Real.log (a * Real.exp x ^ n) = Real.log a + (n : ℝ) * x := by
  rw [Real.log_mul ha.ne' (pow_ne_zero _ (Real.exp_pos x).ne'), Real.log_pow, Real.log_exp]

set_option maxHeartbeats 450000 in
/-- Convex log Gauss norms of the nonzero rational coefficients give concavity of
the actual log radius of their scalar series wherever its capped radius is positive. -/
theorem concaveOn_logGaussSeriesCappedRadius (c : ℕ → RatFunc K) {s : Set ℝ}
    (hs : Convex ℝ s) (hPos : ∀ x ∈ s, 0 < gaussSeriesCappedRadius c x)
    (hConvex : ∀ n : ℕ, c n ≠ 0 → ConvexOn ℝ s (logGaussRationalNorm (c n))) :
    ConcaveOn ℝ s (fun x => Real.log (gaussSeriesCappedRadius c x).toReal) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  let z := u * x + v * y
  have hz : z ∈ s := hs hx hy hu hv huv
  let L (w : ℝ) := Real.log (gaussSeriesCappedRadius c w).toReal
  change u * L x + v * L y ≤ L z
  by_contra! h
  let ε := (u * L x + v * L y - L z) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let a := L x - ε
  let b := L y - ε
  let d := u * L x + v * L y - ε
  have hd : d = u * a + v * b := by
    dsimp [d, a, b]
    linear_combination ε * huv
  have hLtRadius (w : ℝ) (hw : w ∈ s) :
      ENNReal.ofReal (Real.exp (L w - ε)) < (gaussScalarSeries c w).radius := by
    apply lt_of_lt_of_le _ (min_le_right (ENNReal.ofReal (Real.exp w)) _)
    apply (ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (gaussSeriesCappedRadius_ne_top c w)).mpr
    have hReal := ENNReal.toReal_pos_iff.mpr ⟨hPos w hw, (gaussSeriesCappedRadius_ne_top c w).lt_top⟩
    exact ((Real.exp_lt_exp.mpr (sub_lt_self _ hε))).trans_eq (Real.exp_log hReal)
  obtain ⟨A, hA, hAx⟩ := (gaussScalarSeries c x).norm_mul_pow_le_of_lt_radius (hLtRadius x hx)
  obtain ⟨B, hB, hBy⟩ := (gaussScalarSeries c y).norm_mul_pow_le_of_lt_radius (hLtRadius y hy)
  let M := Real.exp (u * Real.log A + v * Real.log B)
  have hTerm (n : ℕ) : ‖gaussScalarSeries c z n‖ * Real.exp d ^ n ≤ M := by
    by_cases hn : c n = 0
    · rw [norm_gaussScalarSeries, hn, map_zero, NNReal.coe_zero, zero_mul]
      exact (Real.exp_pos _).le
    · have hXP := norm_gaussScalarSeries_pos c x n hn
      have hYP := norm_gaussScalarSeries_pos c y n hn
      have hZP := norm_gaussScalarSeries_pos c z n hn
      have hAx' : ‖gaussScalarSeries c x n‖ * Real.exp a ^ n ≤ A := by
        simpa only [a, Real.coe_toNNReal _ (Real.exp_pos (L x - ε)).le] using hAx n
      have hBy' : ‖gaussScalarSeries c y n‖ * Real.exp b ^ n ≤ B := by
        simpa only [b, Real.coe_toNNReal _ (Real.exp_pos (L y - ε)).le] using hBy n
      have hLogA := (Real.log_le_log_iff (mul_pos hXP (pow_pos (Real.exp_pos a) n)) hA).mpr hAx'
      have hLogB := (Real.log_le_log_iff (mul_pos hYP (pow_pos (Real.exp_pos b) n)) hB).mpr hBy'
      rw [log_mul_exp_pow hXP] at hLogA
      rw [log_mul_exp_pow hYP] at hLogB
      have hMix := (hConvex n hn).2 hx hy hu hv huv
      change logGaussRationalNorm (c n) z ≤
        u * logGaussRationalNorm (c n) x + v * logGaussRationalNorm (c n) y at hMix
      unfold logGaussRationalNorm at hMix
      rw [← norm_gaussScalarSeries c z n, ← norm_gaussScalarSeries c x n,
        ← norm_gaussScalarSeries c y n] at hMix
      apply (Real.log_le_log_iff (mul_pos hZP (pow_pos (Real.exp_pos d) n)) (Real.exp_pos _)).mp
      change Real.log (‖gaussScalarSeries c z n‖ * Real.exp d ^ n) ≤
        Real.log (Real.exp (u * Real.log A + v * Real.log B))
      rw [log_mul_exp_pow hZP, Real.log_exp]
      calc
        _ ≤ (u * Real.log ‖gaussScalarSeries c x n‖ + v * Real.log ‖gaussScalarSeries c y n‖) +
            (n : ℝ) * d := add_le_add_right hMix _
        _ = u * (Real.log ‖gaussScalarSeries c x n‖ + (n : ℝ) * a) +
            v * (Real.log ‖gaussScalarSeries c y n‖ + (n : ℝ) * b) := by rw [hd]; ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hLogA hu) (mul_le_mul_of_nonneg_left hLogB hv)
  have hDle : d ≤ z := by
    have hX := mul_le_mul_of_nonneg_left (log_gaussSeriesCappedRadius_le c x (hPos x hx)) hu
    have hY := mul_le_mul_of_nonneg_left (log_gaussSeriesCappedRadius_le c y (hPos y hy)) hv
    dsimp [d, z]
    linarith
  have hD : ENNReal.ofReal (Real.exp d) ≤ gaussSeriesCappedRadius c z := by
    refine le_min (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hDle)) ?_
    apply (gaussScalarSeries c z).le_radius_of_bound M
    intro n
    rw [Real.coe_toNNReal _ (Real.exp_pos d).le]
    exact hTerm n
  have hDReal := ENNReal.toReal_mono (gaussSeriesCappedRadius_ne_top c z) hD
  rw [ENNReal.toReal_ofReal (Real.exp_pos d).le] at hDReal
  have hRealZ := ENNReal.toReal_pos_iff.mpr ⟨hPos z hz, (gaussSeriesCappedRadius_ne_top c z).lt_top⟩
  have hLz := (Real.log_le_log_iff (Real.exp_pos d) hRealZ).mpr hDReal
  rw [Real.log_exp] at hLz
  change d ≤ L z at hLz
  dsimp [d, ε] at hLz
  linarith

/-- A geometric increase of the coefficient norms gives a reciprocal lower bound
for the change of capped radius. -/
theorem gaussSeriesCappedRadius_le_of_coefficientGrowth (c : ℕ → RatFunc K)
    {x y A : ℝ} (hxy : x ≤ y) (hA : 1 ≤ A)
    (hGrowth : ∀ n : ℕ, (gaussRationalNNNorm (Real.toNNReal_pos.mpr (Real.exp_pos y)) (c n) : ℝ) ≤
      (gaussRationalNNNorm (Real.toNNReal_pos.mpr (Real.exp_pos x)) (c n) : ℝ) * A ^ n) :
    ENNReal.ofReal ((gaussSeriesCappedRadius c x).toReal / A) ≤ gaussSeriesCappedRadius c y := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine le_min ?_ ?_
  · apply ENNReal.ofReal_le_ofReal
    apply (div_le_self ENNReal.toReal_nonneg hA).trans
    have hX := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (show gaussSeriesCappedRadius c x ≤ ENNReal.ofReal (Real.exp x) from min_le_left _ _)
    rw [ENNReal.toReal_ofReal (Real.exp_pos x).le] at hX
    exact hX.trans (Real.exp_le_exp.mpr hxy)
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    let r' := r * A.toNNReal
    have hR : (r : ℝ) < (gaussSeriesCappedRadius c x).toReal / A :=
      (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
    have hr' : (r' : ℝ) < (gaussSeriesCappedRadius c x).toReal := by
      change (↑(r * A.toNNReal) : ℝ) < _
      rw [NNReal.coe_mul, Real.coe_toNNReal A hA₀.le]
      exact (lt_div_iff₀ hA₀).mp hR
    have hStrict : (r' : ℝ≥0∞) < (gaussScalarSeries c x).radius := by
      apply lt_of_lt_of_le _ (min_le_right (ENNReal.ofReal (Real.exp x)) _)
      simpa only [ENNReal.ofReal_coe_nnreal] using
        (ENNReal.ofReal_lt_iff_lt_toReal (NNReal.coe_nonneg r')
          (gaussSeriesCappedRadius_ne_top c x)).mpr hr'
    obtain ⟨C, _, hC⟩ := (gaussScalarSeries c x).norm_mul_pow_le_of_lt_radius hStrict
    apply (gaussScalarSeries c y).le_radius_of_bound C
    intro n
    calc
      ‖gaussScalarSeries c y n‖ * (r : ℝ) ^ n ≤
          (‖gaussScalarSeries c x n‖ * A ^ n) * (r : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (NNReal.coe_nonneg r) n)
        simpa only [norm_gaussScalarSeries] using hGrowth n
      _ = ‖gaussScalarSeries c x n‖ * (r' : ℝ) ^ n := by
        change _ = ‖gaussScalarSeries c x n‖ * (↑(r * A.toNNReal) : ℝ) ^ n
        rw [NNReal.coe_mul, Real.coe_toNNReal A hA₀.le, mul_pow]
        ring
      _ ≤ C := hC n

end EValuesFactorization
