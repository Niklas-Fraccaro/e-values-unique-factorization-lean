import EValuesFactorization.GenericGaussPointTarget
import EValuesFactorization.TateDiskFromRadius
import EValuesFactorization.TatePolynomialTaylorSubstitution
import EValuesFactorization.TateFractionCyclicVector

/-! Analytic realization of the normalized ordinary solution at a Gauss point. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {d : ℕ} {r : ℝ≥0} [Fact (0 < r)]

/-- Polynomial evaluation at a translated analytic coordinate. -/
def analyticPolynomialAt (t : E) : K[X] →+* TateDisk E r :=
  (Polynomial.aeval (algebraMap E (TateDisk E r) t + coordinate r)).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap K E))

omit [IsUltrametricDist K] [CharZero K] in
theorem taylor_analyticPolynomialAt (t : E) (P : K[X]) :
    taylor r (analyticPolynomialAt t P) = polynomialTaylorAt t P := by
  have h : (taylor (K := E) r).comp (analyticPolynomialAt (K := K) t) = polynomialTaylorAt t := by
    apply Polynomial.ringHom_ext
    · intro c
      change taylor r (Polynomial.aeval _ ((Polynomial.C c).map (algebraMap K E))) =
        polynomialTaylorAt t (Polynomial.C c)
      simp [polynomialTaylorAt, taylor_algebraMap]
    · change taylor r (Polynomial.aeval _ ((Polynomial.X : K[X]).map (algebraMap K E))) =
        polynomialTaylorAt t (Polynomial.X : K[X])
      simp [polynomialTaylorAt, taylor_algebraMap, taylor_coordinate, add_comm]
  exact RingHom.congr_fun h P

/-- On an interior disk at any center realizing the unit Gauss norm, the
pinning of the ordinary solution extends to the Tate algebra. -/
theorem exists_analytic_ordinaryPointFundamental_at_isGaussPoint
    {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (hR : (r : ℝ≥0∞) < matrixPowerSeriesRadius
      (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1) T U)) :
    let ξ := analyticPolynomialAt (K := K) (r := r) t
    ∃ V : Matrix (Fin d) (Fin d) (TateDisk E r),
      (evalAtZero r).mapMatrix V = 1 ∧ ξ T • V.map derivative = ξ.mapMatrix U * V := by
  let f := algebraMap K E
  letI : CharZero E := charZero_of_injective_algebraMap f.injective
  let Z := formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t)
  let ξ := analyticPolynomialAt (K := K) (r := r) t
  have hZR : (r : ℝ≥0∞) < matrixPowerSeriesRadius Z := by
    change (r : ℝ≥0∞) < matrixPowerSeriesRadius
      (formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t))
    rw [matrixPowerSeriesRadius_fundamentalMatrix_at_isGaussPoint zero_lt_one ht T hT U]
    exact hR
  choose entries hEntries using fun i j => exists_taylor_eq_of_lt_powerSeriesRadius (Z i j)
    (hZR.trans_le (matrixPowerSeriesRadius_le_entry Z i j))
  let V : Matrix (Fin d) (Fin d) (TateDisk E r) := entries
  have hEval : (T.map f).eval t ≠ 0 := by
    intro hZ
    apply hT
    apply eq_zero_of_gaussNNNorm_eq_zero (zero_lt_one : (0 : ℝ≥0) < 1)
    have h := ht T
    rw [← Polynomial.eval_map, hZ, nnnorm_zero] at h
    exact h.symm
  have hPoly (P : K[X]) : polynomialTaylorAt t P = ordinaryPointPolynomialSeries t (P.map f) := by
    change (↑(Polynomial.taylor t (P.map f)) : E⟦X⟧) = ↑(ordinaryPointPolynomialShift t (P.map f))
    rw [Polynomial.taylor_apply, ordinaryPointPolynomialShift_apply]
  refine ⟨V, ?_, ?_⟩
  · have h : (PowerSeries.constantCoeff E).mapMatrix Z = 1 := formalFundamentalMatrix_constantCoeff _
    rw [← h]
    ext i j : 1
    change evalAtZero r (V i j) = PowerSeries.constantCoeff E (Z i j)
    rw [← constantCoeff_taylor, hEntries]
  · ext i j : 1
    apply taylor_injective r
    change taylor r (ξ T * derivative (V i j)) = taylor r ((ξ.mapMatrix U * V) i j)
    rw [map_mul, taylor_analyticPolynomialAt, taylor_derivative, hEntries, hPoly, Matrix.mul_apply, map_sum]
    have h := ordinaryPointClearedMatrix_fundamental_cleared (T.map f) (U.map (Polynomial.map f)) t hEval i j
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    change ordinaryPointPolynomialSeries t ((U i k).map f) * Z k j =
      taylor r (ξ (U i k)) * taylor r (V k j)
    rw [taylor_analyticPolynomialAt, hPoly, hEntries]

end EValuesFactorization.TateDisk
