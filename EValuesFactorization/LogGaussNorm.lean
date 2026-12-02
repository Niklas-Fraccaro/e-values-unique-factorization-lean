import EValuesFactorization.GaussRationalField
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! Convexity of log Gauss norms along the radial variable. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NormedField K]

private theorem gaussNNNorm_pos {r : ℝ≥0} (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) :
    0 < gaussNNNorm r P :=
  pos_iff_ne_zero.mpr (fun h => hP (eq_zero_of_gaussNNNorm_eq_zero hr h))

/-- The logarithm of the polynomial Gauss norm at radius `exp x`. -/
def logGaussNorm (P : K[X]) (x : ℝ) : ℝ :=
  Real.log (gaussNNNorm (Real.exp x).toNNReal P : ℝ)

private theorem log_weightedCoeff (c : K) (hc : c ≠ 0) (i : ℕ) (x : ℝ) :
    Real.log (‖c‖ * (↑(Real.exp x).toNNReal : ℝ) ^ i) =
      Real.log ‖c‖ + (i : ℝ) * x := by
  have hx := Real.exp_pos x
  rw [Real.coe_toNNReal _ hx.le, Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hx.ne'),
    Real.log_pow, Real.log_exp]

private theorem log_weightedCoeff_le (P : K[X]) {i : ℕ} (hi : i ∈ P.support) (x : ℝ) :
    Real.log ‖P.coeff i‖ + (i : ℝ) * x ≤ logGaussNorm P x := by
  have hc := Polynomial.mem_support_iff.mp hi
  have hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
  have hP : P ≠ 0 := fun h => hc (by simp [h])
  rw [← log_weightedCoeff _ hc, logGaussNorm]
  apply (Real.log_le_log_iff (mul_pos (norm_pos_iff.mpr hc) (pow_pos (NNReal.coe_pos.mpr hr) _))
    (NNReal.coe_pos.mpr (gaussNNNorm_pos hr hP))).mpr
  exact_mod_cast gaussNNNorm_coeff_le (Real.exp x).toNNReal P i

private theorem exists_logGaussNorm_eq (P : K[X]) (hP : P ≠ 0) (x : ℝ) :
    ∃ i ∈ P.support, logGaussNorm P x = Real.log ‖P.coeff i‖ + (i : ℝ) * x := by
  obtain ⟨i, hi, he⟩ := P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hP)
    (fun j => ‖P.coeff j‖₊ * (Real.exp x).toNNReal ^ j)
  refine ⟨i, hi, ?_⟩
  rw [logGaussNorm, gaussNNNorm, he, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]
  exact log_weightedCoeff _ (Polynomial.mem_support_iff.mp hi) i x

/-- A nonzero polynomial has convex log Gauss norm on the entire logarithmic radius line. -/
theorem convex_logGaussNorm (P : K[X]) (hP : P ≠ 0) :
    ConvexOn ℝ Set.univ (logGaussNorm P) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change logGaussNorm P (a * x + b * y) ≤ a * logGaussNorm P x + b * logGaussNorm P y
  obtain ⟨i, hi, he⟩ := exists_logGaussNorm_eq P hP (a * x + b * y)
  rw [he]
  calc
    _ = a * (Real.log ‖P.coeff i‖ + (i : ℝ) * x) +
        b * (Real.log ‖P.coeff i‖ + (i : ℝ) * y) := by
      linear_combination -(Real.log ‖P.coeff i‖) * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (log_weightedCoeff_le P hi x) ha)
      (mul_le_mul_of_nonneg_left (log_weightedCoeff_le P hi y) hb)

/-- If the lowest nonzero coefficient dominates at one radius, the log Gauss
norm is affine at every smaller radius. -/
theorem logGaussNorm_eq_of_trailing_dominant (P : K[X]) (d : ℕ) {x₀ x : ℝ}
    (hd : d ∈ P.support) (hTrailing : ∀ i ∈ P.support, d ≤ i)
    (hDominant : logGaussNorm P x₀ = Real.log ‖P.coeff d‖ + (d : ℝ) * x₀)
    (hx : x ≤ x₀) :
    logGaussNorm P x = Real.log ‖P.coeff d‖ + (d : ℝ) * x := by
  have hP : P ≠ 0 := fun h => (Polynomial.mem_support_iff.mp hd) (by simp [h])
  apply le_antisymm _ (log_weightedCoeff_le P hd x)
  obtain ⟨i, hi, hMax⟩ := exists_logGaussNorm_eq P hP x
  have hMax₀ := log_weightedCoeff_le P hi x₀
  rw [hDominant] at hMax₀
  rw [hMax]
  have hdi : (d : ℝ) ≤ i := by exact_mod_cast hTrailing i hi
  nlinarith only [hMax₀, mul_nonneg (sub_nonneg.mpr hdi) (sub_nonneg.mpr hx)]

variable [IsUltrametricDist K]

/-- The logarithm of the norm in the rational Gauss field at radius `exp x`. -/
def logGaussRationalNorm (f : RatFunc K) (x : ℝ) : ℝ :=
  Real.log (gaussRationalNNNorm (Real.toNNReal_pos.mpr (Real.exp_pos x)) f : ℝ)

theorem logGaussRationalNorm_quotient (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x : ℝ) :
    logGaussRationalNorm (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) x =
      logGaussNorm P x - logGaussNorm Q x := by
  have hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
  unfold logGaussRationalNorm logGaussNorm
  rw [map_div₀, gaussRationalNNNorm_algebraMap, gaussRationalNNNorm_algebraMap,
    NNReal.coe_div, Real.log_div (NNReal.coe_pos.mpr (gaussNNNorm_pos hr hP)).ne'
      (NNReal.coe_pos.mpr (gaussNNNorm_pos hr hQ)).ne']

/-- The log norm of a rational function is convex on any radial interval
where its denominator has affine log Gauss norm. -/
theorem convexOn_logGaussRationalNorm_of_affineDenominator
    (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) {s : Set ℝ} (hs : Convex ℝ s) (a b : ℝ)
    (hAffine : ∀ x ∈ s, logGaussNorm Q x = a * x + b) :
    ConvexOn ℝ s
      (logGaussRationalNorm (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  have hxy := hs hx hy hu hv huv
  have hConv := (convex_logGaussNorm P hP).2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  rw [logGaussRationalNorm_quotient P Q hP hQ, logGaussRationalNorm_quotient P Q hP hQ,
    logGaussRationalNorm_quotient P Q hP hQ, hAffine _ hx, hAffine _ hy, hAffine _ hxy]
  simp only [smul_eq_mul] at hConv ⊢
  have hA : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
    linear_combination -b * huv
  rw [hA]
  linarith only [hConv]

end EValuesFactorization
