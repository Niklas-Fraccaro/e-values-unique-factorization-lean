import EValuesFactorization.GenericConnectionCoefficients

/-! The pinned fundamental matrix has the same radius at any realization of the Gauss point. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [NontriviallyNormedField E] [Algebra K E] {d : ℕ} {r : ℝ≥0}

omit [IsUltrametricDist K] in
private theorem norm_coeff_ordinaryPointFundamental_of_isGaussPoint (hr : 0 < r)
    {t : E} (ht : IsGaussPoint (K := K) r t)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X]) (n : ℕ) (i j : Fin d) :
    let f := algebraMap K E
    ‖PowerSeries.coeff E n
      (formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t) i j)‖₊ =
      gaussNNNorm r (dividedPolynomialConnectionSequence T U n i j) / (gaussNNNorm r T) ^ n := by
  let f := algebraMap K E
  letI : CharZero E := charZero_of_injective_algebraMap f.injective
  have hEval : (T.map f).eval t ≠ 0 := by
    intro h
    apply hT
    apply eq_zero_of_gaussNNNorm_eq_zero hr
    have h' := ht T
    rw [← Polynomial.eval_map, h, nnnorm_zero] at h'
    exact h'.symm
  change ‖PowerSeries.coeff E n
    (formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t) i j)‖₊ = _
  rw [ordinaryPoint_fundamental_coeff _ _ _ hEval, ← dividedPolynomialConnectionSequence_mapCoeff,
    Polynomial.eval_map, Polynomial.eval_map, nnnorm_div, nnnorm_pow, ht, ht]

/-- Every realizing Gauss point has the same normalized solution radius as
the canonical point of the completed rational Gauss field. -/
theorem matrixPowerSeriesRadius_fundamentalMatrix_at_isGaussPoint (hr : 0 < r)
    {t : E} (ht : IsGaussPoint (K := K) r t)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X]) :
    let f := algebraMap K E
    matrixPowerSeriesRadius
      (formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t)) =
      matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) := by
  let f := algebraMap K E
  let V := formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t)
  let W := gaussPointFundamentalMatrix hr T U
  have hNorm (n : ℕ) (i j : Fin d) :
      ‖PowerSeries.coeff E n (V i j)‖₊ = ‖PowerSeries.coeff (CompletedGaussField K hr) n (W i j)‖₊ := by
    have h := norm_coeff_ordinaryPointFundamental_of_isGaussPoint hr ht T hT U n i j
    have h' := norm_coeff_ordinaryPointFundamental_of_isGaussPoint hr
      (CompletedGaussField.isGaussPoint (K := K) hr) T hT U n i j
    exact h.trans h'.symm
  change matrixPowerSeriesRadius V = matrixPowerSeriesRadius W
  unfold matrixPowerSeriesRadius
  refine iInf_congr fun i => iInf_congr fun j => ?_
  change (FormalMultilinearSeries.ofScalars E (fun n => PowerSeries.coeff E n (V i j))).radius =
    (FormalMultilinearSeries.ofScalars (CompletedGaussField K hr)
      (fun n => PowerSeries.coeff (CompletedGaussField K hr) n (W i j))).radius
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm]
  simp only [← coe_nnnorm, hNorm]

end EValuesFactorization
