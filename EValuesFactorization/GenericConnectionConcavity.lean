import EValuesFactorization.GaussConnectionPositivity
import EValuesFactorization.GenericConnectionCoefficients

/-! Radial log concavity for the actual generic formal fundamental matrix. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {r : ℕ}

omit [CharZero K] in
private theorem logGaussNorm_pow (T : K[X]) (n : ℕ) (x : ℝ) :
    logGaussNorm (T ^ n) x = (n : ℝ) * logGaussNorm T x := by
  let hρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  unfold logGaussNorm
  rw [← gaussRationalNNNorm_algebraMap hρ (T ^ n), map_pow, map_pow,
    gaussRationalNNNorm_algebraMap, NNReal.coe_pow, Real.log_pow]

include p in
/-- When the trailing denominator coefficient dominates at the outside radius,
the exact capped entry radius is logarithmically concave throughout the inside interval. -/
theorem concaveOn_log_gaussPointFundamentalMatrix_entry_cappedRadius
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (d : ℕ) (x₀ : ℝ) (hd : d ∈ T.support) (hTrailing : ∀ i ∈ T.support, d ≤ i)
    (hDominant : logGaussNorm T x₀ = Real.log ‖T.coeff d‖ + (d : ℝ) * x₀)
    (i j : Fin r) :
    ConcaveOn ℝ (Set.Iic x₀) (fun x => Real.log
      (min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius
        (gaussPointFundamentalMatrix (Real.toNNReal_pos.mpr (Real.exp_pos x)) T U i j))).toReal) := by
  let P (n : ℕ) := dividedPolynomialConnectionSequence T U n i j
  let Q (n : ℕ) := T ^ n
  let c (n : ℕ) := algebraMap K[X] (RatFunc K) (P n) / algebraMap K[X] (RatFunc K) (Q n)
  have hFun :
      (fun x : ℝ => Real.log (min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius
        (gaussPointFundamentalMatrix (Real.toNNReal_pos.mpr (Real.exp_pos x)) T U i j))).toReal) =
      (fun x : ℝ => Real.log (gaussSeriesCappedRadius c x).toReal) := by
    funext x
    rw [gaussPointFundamentalMatrix_entry_cappedRadius x T hT U]
  rw [hFun]
  apply concaveOn_logGaussSeriesCappedRadius c (convex_Iic x₀)
  · intro x _
    exact gaussSeriesCappedRadius_pos_padic p x T hT U i j
  · intro n hn
    have hP : P n ≠ 0 := by
      intro he
      apply hn
      change algebraMap K[X] (RatFunc K) (P n) / algebraMap K[X] (RatFunc K) (Q n) = 0
      rw [he, map_zero, zero_div]
    apply convexOn_logGaussRationalNorm_of_affineDenominator (P n) (Q n) hP
      (pow_ne_zero n hT) (convex_Iic x₀) ((n : ℝ) * d) ((n : ℝ) * Real.log ‖T.coeff d‖)
    intro x hx
    change logGaussNorm (T ^ n) x = _
    rw [logGaussNorm_pow, logGaussNorm_eq_of_trailing_dominant T d hd hTrailing hDominant hx]
    ring

include p in
/-- The minimum over all entries of the actual generic matrix has the same
logarithmic concavity on the punctured interior with a dominant denominator. -/
theorem concaveOn_log_gaussPointMatrixCappedRadius (hr : 0 < r)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (d : ℕ) (x₀ : ℝ) (hd : d ∈ T.support) (hTrailing : ∀ i ∈ T.support, d ≤ i)
    (hDominant : logGaussNorm T x₀ = Real.log ‖T.coeff d‖ + (d : ℝ) * x₀) :
    ConcaveOn ℝ (Set.Iic x₀) (fun x => Real.log (gaussPointMatrixCappedRadius T U x).toReal) := by
  let g (x : ℝ) := gaussPointFundamentalMatrix (Real.toNNReal_pos.mpr (Real.exp_pos x)) T U
  let entry (x : ℝ) (ij : Fin r × Fin r) :=
    min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius (g x ij.1 ij.2))
  let M := gaussPointMatrixCappedRadius T U
  have hLe (x : ℝ) (ij : Fin r × Fin r) : M x ≤ entry x ij :=
    le_min (min_le_left _ _)
      ((min_le_right _ _).trans (matrixPowerSeriesRadius_le_entry _ _ _))
  have hExists (x : ℝ) : ∃ ij : Fin r × Fin r, M x = entry x ij := by
    let e : Fin r × Fin r := (⟨0, hr⟩, ⟨0, hr⟩)
    have hNonempty : (Finset.univ : Finset (Fin r × Fin r)).Nonempty :=
      ⟨e, Finset.mem_univ e⟩
    obtain ⟨ij, _, hMin⟩ := Finset.exists_min_image _ (entry x) hNonempty
    refine ⟨ij, le_antisymm (hLe x ij) ?_⟩
    refine le_min (min_le_left _ _) (le_iInf fun i => le_iInf fun j => ?_)
    exact (hMin (i, j) (Finset.mem_univ _)).trans (min_le_right _ _)
  have hPos (x : ℝ) (ij : Fin r × Fin r) : 0 < entry x ij := by
    change 0 < min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius (g x ij.1 ij.2))
    rw [gaussPointFundamentalMatrix_entry_cappedRadius x T hT U]
    exact gaussSeriesCappedRadius_pos_padic p x T hT U ij.1 ij.2
  have hFinite (x : ℝ) (ij : Fin r × Fin r) : entry x ij < ⊤ :=
    (min_le_left _ _).trans_lt ENNReal.ofReal_lt_top
  have hLogLe (x : ℝ) (ij : Fin r × Fin r) :
      Real.log (M x).toReal ≤ Real.log (entry x ij).toReal := by
    obtain ⟨ab, hEq⟩ := hExists x
    have hM : 0 < (M x).toReal := by
      rw [hEq]
      exact ENNReal.toReal_pos_iff.mpr ⟨hPos x ab, hFinite x ab⟩
    exact (Real.log_le_log_iff hM (ENNReal.toReal_pos_iff.mpr ⟨hPos x ij, hFinite x ij⟩)).mpr
      (ENNReal.toReal_mono (hFinite x ij).ne (hLe x ij))
  refine ⟨convex_Iic x₀, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨ij, hEq⟩ := hExists (a * x + b * y)
  have hConcave := concaveOn_log_gaussPointFundamentalMatrix_entry_cappedRadius p T hT U
    d x₀ hd hTrailing hDominant ij.1 ij.2
  have hLocal := hConcave.2 hx hy ha hb hab
  change a * Real.log (M x).toReal + b * Real.log (M y).toReal ≤
    Real.log (M (a * x + b * y)).toReal
  rw [hEq]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hLogLe x ij) ha)
    (mul_le_mul_of_nonneg_left (hLogLe y ij) hb)).trans hLocal

end EValuesFactorization
