import EValuesFactorization.TateMeromorphicTaylor
import EValuesFactorization.GenericFundamentalRadius
import EValuesFactorization.PowerSeriesGaugeRadius

/-! Invariance of the capped normalized Gauss radius under meromorphic gauges. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section Formal

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {d : ℕ}

omit [IsUltrametricDist E] in
private theorem matrixPowerSeriesRadius_eq_top_of_derivative_eq_zero
    (M : Matrix (Fin d) (Fin d) E⟦X⟧) (hM : matrixDerivative (PowerSeries.derivative E) M = 0) :
    matrixPowerSeriesRadius M = ⊤ := by
  have hConst : M = (PowerSeries.C E).mapMatrix ((PowerSeries.constantCoeff E).mapMatrix M) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.derivative.ext
    · have h := congrArg (fun M : Matrix (Fin d) (Fin d) E⟦X⟧ => M i j) hM
      simpa only [matrixDerivative_apply, Matrix.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, PowerSeries.derivative_C] using h
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  apply top_unique
  refine le_iInf fun i => le_iInf fun j => ?_
  rw [congrArg (fun M : Matrix (Fin d) (Fin d) E⟦X⟧ => M i j) hConst]
  exact le_of_eq (powerSeriesRadius_C _).symm

/-- The capped radius of a normalized fundamental matrix is invariant under
a formal gauge when both the gauge and its inverse have at least the cap radius. -/
theorem truncate_formalFundamentalMatrixRadius_eq_of_gauge (ρ : ℝ≥0∞)
    (A B : Matrix (Fin d) (Fin d) E⟦X⟧) (P : (Matrix (Fin d) (Fin d) E⟦X⟧)ˣ)
    (hGauge : matrixDerivative (PowerSeries.derivative E) (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _))
    (hP : ρ ≤ matrixPowerSeriesRadius (P : Matrix (Fin d) (Fin d) E⟦X⟧))
    (hPinv : ρ ≤ matrixPowerSeriesRadius (↑P⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧)) :
    min ρ (matrixPowerSeriesRadius (formalFundamentalMatrix A)) =
      min ρ (matrixPowerSeriesRadius (formalFundamentalMatrix B)) := by
  let D : Matrix (Fin d) (Fin d) E⟦X⟧ →ₗ[E] Matrix (Fin d) (Fin d) E⟦X⟧ :=
    matrixDerivative (PowerSeries.derivative E)
  let Y := formalFundamentalMatrix A
  let W := formalFundamentalMatrix B
  obtain ⟨Yu, hYu⟩ : IsUnit Y := formalFundamentalMatrix_isUnit A
  obtain ⟨Wu, hWu⟩ : IsUnit W := formalFundamentalMatrix_isUnit B
  let Zu := P * Yu
  let Q := Zu⁻¹ * Wu
  let P₀ : Matrix (Fin d) (Fin d) E⟦X⟧ := P
  let Z : Matrix (Fin d) (Fin d) E⟦X⟧ := Zu
  let Zi : Matrix (Fin d) (Fin d) E⟦X⟧ := ↑Zu⁻¹
  let Q₀ : Matrix (Fin d) (Fin d) E⟦X⟧ := Q
  let Qi : Matrix (Fin d) (Fin d) E⟦X⟧ := ↑Q⁻¹
  have hZu : Z = P₀ * Y := by
    change P₀ * (Yu : Matrix (Fin d) (Fin d) E⟦X⟧) = P₀ * Y
    rw [hYu]
  have hQ : Q₀ = Zi * W := by
    change Zi * (Wu : Matrix (Fin d) (Fin d) E⟦X⟧) = Zi * W
    rw [hWu]
  have hDY : D Y = A * Y := formalFundamentalMatrix_derivative A
  have hDW : D W = B * W := formalFundamentalMatrix_derivative B
  have hDZ : D Z = B * Z := by
    rw [hZu]
    have hProd : D (P₀ * Y) = D P₀ * Y + P₀ * D Y :=
      matrixDerivative_mul (PowerSeries.derivative E) P₀ Y
    rw [hProd, hDY, ← mul_assoc P₀, ← add_mul, hGauge, mul_assoc]
  have hDQ : D Q₀ = 0 := by
    rw [hQ]
    exact fundamental_matrix_transition_constant (PowerSeries.derivative E) B Zu W hDZ hDW
  have hDQinv : D Qi = 0 := by
    have h : D (Q₀ * Qi) = D Q₀ * Qi + Q₀ * D Qi :=
      matrixDerivative_mul (PowerSeries.derivative E) Q₀ Qi
    have hQprod : Q₀ * Qi = 1 := Q.mul_inv
    have hD1 : D 1 = 0 := matrixDerivative_one (PowerSeries.derivative E)
    rw [hQprod, hD1, hDQ, zero_mul, zero_add] at h
    apply Q.isUnit.mul_left_cancel
    change Q₀ * D Qi = Q₀ * 0
    rw [mul_zero]
    exact h.symm
  have hProduct : P₀ * Y * Q₀ = W := by
    have hZZi : Z * Zi = 1 := Zu.mul_inv
    rw [← hZu, hQ, ← mul_assoc, hZZi, one_mul]
  have hRadius := truncate_matrixPowerSeriesRadius_eq_of_gauge ρ P Q Y hP hPinv
    (le_top.trans_eq (matrixPowerSeriesRadius_eq_top_of_derivative_eq_zero _ hDQ).symm)
    (le_top.trans_eq (matrixPowerSeriesRadius_eq_top_of_derivative_eq_zero _ hDQinv).symm)
  change min ρ (matrixPowerSeriesRadius (P₀ * Y * Q₀)) = min ρ (matrixPowerSeriesRadius Y) at hRadius
  rw [hProduct] at hRadius
  exact hRadius.symm

end Formal

namespace TateDisk

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {d : ℕ}

/-- Capped radius of the actual normalized fundamental solution of a
meromorphic matrix system expanded at a Gauss point. -/
def meromorphicGaussCappedRadius (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t)
    (A : Matrix (Fin d) (Fin d) (Meromorphic K r)) : ℝ≥0∞ :=
  min (s : ℝ≥0∞) (matrixPowerSeriesRadius
    (formalFundamentalMatrix ((meromorphicTaylorAtGauss hsr ht).mapMatrix A)))

/-- A change of basis over the meromorphic function field preserves the
normalized Gauss radius capped by the Gauss radius. -/
theorem meromorphicGaussCappedRadius_eq_of_gauge (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (A B : Matrix (Fin d) (Fin d) (Meromorphic K r))
    (P : (Matrix (Fin d) (Fin d) (Meromorphic K r))ˣ)
    (hGauge : matrixDerivative meromorphicDerivation (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _)) :
    meromorphicGaussCappedRadius hsr ht A = meromorphicGaussCappedRadius hsr ht B := by
  let φ : Meromorphic K r →+* E⟦X⟧ := meromorphicTaylorAtGauss hsr ht
  let Φ : Matrix (Fin d) (Fin d) (Meromorphic K r) →+* Matrix (Fin d) (Fin d) E⟦X⟧ := φ.mapMatrix
  let P₀ : Matrix (Fin d) (Fin d) (Meromorphic K r) := P
  let Pi : Matrix (Fin d) (Fin d) (Meromorphic K r) := ↑P⁻¹
  let δ : Derivation K (Meromorphic K r) (Meromorphic K r) := meromorphicDerivation
  let D : Matrix (Fin d) (Fin d) E⟦X⟧ →ₗ[E] Matrix (Fin d) (Fin d) E⟦X⟧ :=
    matrixDerivative (PowerSeries.derivative E)
  let Q := Units.map Φ.toMonoidHom P
  let Q₀ : Matrix (Fin d) (Fin d) E⟦X⟧ := Q
  let Qi : Matrix (Fin d) (Fin d) E⟦X⟧ := ↑Q⁻¹
  have hComm (M : Matrix (Fin d) (Fin d) (Meromorphic K r)) :
      D (Φ M) = Φ (matrixDerivative δ M) := by
    apply Matrix.ext
    intro i j
    change PowerSeries.derivative E (φ (M i j)) = φ (δ (M i j))
    exact derivative_meromorphicTaylorAtGauss hsr ht (M i j)
  have hGauge' : D Q₀ + Q₀ * Φ A = Φ B * Q₀ := by
    change D (Φ P₀) + Φ P₀ * Φ A = Φ B * Φ P₀
    change matrixDerivative δ P₀ + P₀ * A = B * P₀ at hGauge
    rw [hComm P₀, ← Φ.map_mul, ← Φ.map_add, hGauge, Φ.map_mul]
  have hQ : (s : ℝ≥0∞) ≤ matrixPowerSeriesRadius Q₀ :=
    le_matrixPowerSeriesRadius_meromorphicTaylorAtGauss hsr ht P₀
  have hQi : (s : ℝ≥0∞) ≤ matrixPowerSeriesRadius Qi :=
    le_matrixPowerSeriesRadius_meromorphicTaylorAtGauss hsr ht Pi
  change min (s : ℝ≥0∞) (matrixPowerSeriesRadius (formalFundamentalMatrix (Φ A))) =
    min (s : ℝ≥0∞) (matrixPowerSeriesRadius (formalFundamentalMatrix (Φ B)))
  exact truncate_formalFundamentalMatrixRadius_eq_of_gauge (s : ℝ≥0∞) (Φ A) (Φ B) Q hGauge'
    hQ hQi

end TateDisk

end EValuesFactorization
