import EValuesFactorization.ChristolGaussGauge
import EValuesFactorization.LocalEulerFundamentalMatrix

/-! Analytic formal gauges preserve the capped radius of a local Euler system. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

set_option maxHeartbeats 1300000 in
/-- An invertible formal gauge whose entries and inverse converge on the
test disk preserves the normalized Euler fundamental radius capped there. -/
theorem capped_localEulerRadius_eq_of_gauge {t : K} (ht : t ≠ 0) (ρ : ℝ≥0∞)
    (A B : Matrix (Fin d) (Fin d) K⟦X⟧) (P : (Matrix (Fin d) (Fin d) K⟦X⟧)ˣ)
    (hP : ρ ≤ matrixPowerSeriesRadius (P : Matrix (Fin d) (Fin d) K⟦X⟧))
    (hPinv : ρ ≤ matrixPowerSeriesRadius (↑P⁻¹ : Matrix (Fin d) (Fin d) K⟦X⟧))
    (hGauge : (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative (P : Matrix (Fin d) (Fin d) K⟦X⟧) +
      (P : Matrix (Fin d) (Fin d) K⟦X⟧) * A = B * (P : Matrix (Fin d) (Fin d) K⟦X⟧)) :
    min ρ (matrixPowerSeriesRadius (localEulerFundamentalMatrix t B)) =
      min ρ (matrixPowerSeriesRadius (localEulerFundamentalMatrix t A)) := by
  let x := PowerSeries.C K t + PowerSeries.X
  let Y := localEulerFundamentalMatrix t A
  let Z := localEulerFundamentalMatrix t B
  let U : Matrix (Fin d) (Fin d) K⟦X⟧ := P
  let W := U * Y
  have hY : x • formalMatrixDerivative Y = A * Y := localEulerFundamentalMatrix_equation ht A
  have hW : x • formalMatrixDerivative W = B * W := by
    change x • matrixDerivative (PowerSeries.derivative K) (U * Y) = B * (U * Y)
    rw [matrixDerivative_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
    change (x • formalMatrixDerivative U) * Y + U * (x • formalMatrixDerivative Y) = _
    rw [hY, ← mul_assoc U, ← add_mul, hGauge, mul_assoc]
  have hWu : IsUnit W := P.isUnit.mul (localEulerFundamentalMatrix_isUnit t A)
  have hWu₀ : IsUnit ((PowerSeries.constantCoeff K).mapMatrix W) :=
    hWu.map (PowerSeries.constantCoeff K).mapMatrix
  obtain ⟨Q, hQ⟩ := hWu₀
  have hWR : matrixPowerSeriesRadius W = matrixPowerSeriesRadius Z := by
    have hWZ : W = Z * (PowerSeries.C K).mapMatrix (Q : Matrix (Fin d) (Fin d) K) := by
      rw [hQ]
      exact eq_localEulerFundamentalMatrix_mul_constantCoeff ht B W hW
    rw [hWZ, matrixPowerSeriesRadius_mul_const_eq]
  have hOne : ρ ≤ matrixPowerSeriesRadius (1 : Matrix (Fin d) (Fin d) K⟦X⟧) := by
    rw [← map_one (PowerSeries.C K).mapMatrix, matrixPowerSeriesRadius_const]
    exact le_top
  have hA := truncate_matrixPowerSeriesRadius_eq_of_gauge ρ P 1 Y hP hPinv hOne
    (by simpa only [inv_one, Units.val_one] using hOne)
  change min ρ (matrixPowerSeriesRadius (W * (1 : Matrix (Fin d) (Fin d) K⟦X⟧))) =
    min ρ (matrixPowerSeriesRadius Y) at hA
  rw [mul_one, hWR] at hA
  exact hA

end EValuesFactorization
