import EValuesFactorization.GaussDiskTranslation
import EValuesFactorization.TateDiskFromRadius
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Analytic transport of a matrix germ with nonzero determinant to the generic disk. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {t : E}

/-- A matrix germ from a larger disk translates to a formal unit at the Gauss center
with entrywise radius at least the Gauss radius. -/
theorem exists_matrix_translateToGaussPoint_of_lt_radius
    (ht : IsGaussPoint (K := K) r t) (Y : Matrix ι ι K⟦X⟧) (hDet : Y.det ≠ 0)
    (hRadius : (r : ℝ≥0∞) < matrixPowerSeriesRadius Y) :
    ∃ A : Matrix ι ι (TateDisk K r),
      (taylor r).mapMatrix A = Y ∧
      IsUnit (((taylor r).comp (translateToGaussPoint ht)).mapMatrix A) ∧
      (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius
        (((taylor r).comp (translateToGaussPoint ht)).mapMatrix A) := by
  have hEntry (i j : ι) : (r : ℝ≥0∞) < powerSeriesRadius (Y i j) :=
    hRadius.trans_le (matrixPowerSeriesRadius_le_entry Y i j)
  choose A hA using fun i j => exists_taylor_eq_of_lt_powerSeriesRadius (Y i j) (hEntry i j)
  have hAY : (taylor r).mapMatrix A = Y := Matrix.ext hA
  have hADet : Matrix.det A ≠ 0 := by
    intro hZero
    apply hDet
    rw [← hAY, ← RingHom.map_det, hZero, map_zero]
  let shift : TateDisk K r →+* E⟦X⟧ := (taylor r).comp (translateToGaussPoint ht)
  have hShiftDet : PowerSeries.constantCoeff E ((shift.mapMatrix A).det) ≠ 0 := by
    rw [← RingHom.map_det]
    change evalGaussPoint ht (Matrix.det A) ≠ 0
    intro hZero
    apply hADet
    apply (isometry_evalGaussPoint ht).injective
    simpa only [map_zero] using hZero
  refine ⟨A, hAY, (Matrix.isUnit_iff_isUnit_det (shift.mapMatrix A)).mpr ?_, ?_⟩
  · exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hShiftDet)
  · refine le_iInf fun i => le_iInf fun j => ?_
    exact le_powerSeriesRadius_taylor_translateToGaussPoint ht (A i j)

end EValuesFactorization.TateDisk
