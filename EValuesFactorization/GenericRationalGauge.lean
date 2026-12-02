import EValuesFactorization.GenericFundamentalRadius
import FormalFundamentalMatrixUnit

/-! Rational changes of basis preserve the capped radius of the actual
normalized fundamental matrix at the Gauss point. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section TaylorDerivative

variable {K E : Type*} [NormedField K] [NontriviallyNormedField E] [Algebra K E]

/-- Polynomial expansion at a point commutes with ordinary differentiation. -/
theorem derivative_polynomialTaylorAt (t : E) (P : K[X]) :
    PowerSeries.derivative E (polynomialTaylorAt t P) = polynomialTaylorAt t P.derivative := by
  let φ := algebraMap K E
  change PowerSeries.derivative E (↑(Polynomial.taylor t (P.map φ)) : E⟦X⟧) =
    (↑(Polynomial.taylor t (P.derivative.map φ)) : E⟦X⟧)
  rw [PowerSeries.derivative_coe, Polynomial.taylor_apply, Polynomial.taylor_apply,
    Polynomial.derivative_comp, Polynomial.derivative_map]
  simp

/-- Rational expansion at a Gauss point commutes with the ordinary rational
derivative. The quotient rule follows by canceling the unit Taylor denominator. -/
theorem derivative_rationalTaylorAt {r : ℝ≥0} (hr : 0 < r) {t : E}
    (ht : IsGaussPoint (K := K) r t) (f : RatFunc K) :
    PowerSeries.derivative E (rationalTaylorAt hr ht f) =
      rationalTaylorAt hr ht (stage14_rationalOrdinaryDerivation f) := by
  let M := algebraMap K[X] (RatFunc K)
  let τ : RatFunc K →+* E⟦X⟧ := rationalTaylorAt hr ht
  let δ : Derivation K (RatFunc K) (RatFunc K) := stage14_rationalOrdinaryDerivation
  let D := PowerSeries.derivative E
  have hPoly (P : K[X]) : D (τ (M P)) = τ (δ (M P)) := by
    change PowerSeries.derivative E (rationalTaylorAt hr ht (M P)) =
      rationalTaylorAt hr ht (stage14_rationalOrdinaryDerivation (M P))
    rw [stage14_rationalOrdinaryDerivation_polynomial, rationalTaylorAt_algebraMap,
      rationalTaylorAt_algebraMap, derivative_polynomialTaylorAt]
  obtain ⟨P, Q, hQ, hF⟩ := IsFractionRing.div_surjective (A := K[X]) f
  have hQ₀ : M Q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hUnit : IsUnit (τ (M Q)) := (isUnit_iff_ne_zero.mpr hQ₀).map τ
  have hProd : M Q * f = M P := by
    rw [← hF, mul_comm (M Q), div_mul_cancel₀ _ hQ₀]
  have hProdT : τ (M Q) * τ f = τ (M P) := by rw [← map_mul, hProd]
  have hRat : τ (δ (M P)) = τ (M Q) * τ (δ f) + τ f * τ (δ (M Q)) := by
    rw [← hProd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  have hFormal : τ (δ (M P)) = τ (M Q) * D (τ f) + τ f * τ (δ (M Q)) := by
    rw [← hPoly, ← hProdT, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hPoly]
  exact hUnit.mul_left_cancel (add_right_cancel (hFormal.symm.trans hRat))

end TaylorDerivative

section GaussGauge

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {d : ℕ} {r : ℝ≥0}

/-- The pinned Gauss-point fundamental matrix solves the rationally expanded
system for its cleared connection. -/
theorem gaussPointFundamentalMatrix_derivative_eq_rationalTaylor (hr : 0 < r)
    (A : Matrix (Fin d) (Fin d) (RatFunc K)) (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin d) (Fin d) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j) :
    formalMatrixDerivative (gaussPointFundamentalMatrix hr T U) =
      (rationalTaylorAt hr (CompletedGaussField.isGaussPoint hr)).mapMatrix A *
        gaussPointFundamentalMatrix hr T U := by
  let L := CompletedGaussField K hr
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let t := CompletedGaussField.point (K := K) hr
  let φ := algebraMap K L
  let τ : RatFunc K →+* L⟦X⟧ := rationalTaylorAt hr (CompletedGaussField.isGaussPoint hr)
  let M := algebraMap K[X] (RatFunc K)
  let B := ordinaryPointClearedMatrix (T.map φ) (U.map (Polynomial.map φ)) t
  have hTaylor (P : K[X]) : ordinaryPointPolynomialSeries t (P.map φ) = polynomialTaylorAt t P := by
    change (↑(ordinaryPointPolynomialShift t (P.map φ)) : L⟦X⟧) =
      (↑(Polynomial.taylor t (P.map φ)) : L⟦X⟧)
    rw [ordinaryPointPolynomialShift_apply, Polynomial.taylor_apply]
  have hTc : PowerSeries.constantCoeff L (polynomialTaylorAt t T) ≠ 0 := by
    intro hz
    apply hT
    apply eq_zero_of_gaussNNNorm_eq_zero hr
    rw [← CompletedGaussField.isGaussPoint hr T, ← constantCoeff_polynomialTaylorAt, hz, nnnorm_zero]
  have hB : B = τ.mapMatrix A := by
    ext i j : 1
    change ordinaryPointPolynomialSeries t ((U i j).map φ) *
      (ordinaryPointPolynomialSeries t (T.map φ))⁻¹ = τ (A i j)
    have h := τ.congr_arg (hClear i j)
    change τ (M (U i j)) = τ (M T * A i j) at h
    rw [map_mul] at h
    simp only [τ, M, rationalTaylorAt_algebraMap] at h
    rw [hTaylor, hTaylor, h, mul_comm (polynomialTaylorAt t T), mul_assoc,
      PowerSeries.mul_inv_cancel _ hTc, mul_one]
  change (formalFundamentalMatrix B).map (PowerSeries.derivative L) =
    τ.mapMatrix A * formalFundamentalMatrix B
  rw [formalFundamentalMatrix_derivative, hB]

omit [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] in
private theorem inverse_rationalGauge_relation {k : Type*} [Field k]
    (A B : Matrix (Fin d) (Fin d) (RatFunc k)) (P : (Matrix (Fin d) (Fin d) (RatFunc k))ˣ)
    (hP : matrixDerivative stage14_rationalOrdinaryDerivation (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _)) :
    matrixDerivative stage14_rationalOrdinaryDerivation (↑P⁻¹) + (↑P⁻¹ : Matrix _ _ _) * B =
      A * (↑P⁻¹ : Matrix _ _ _) := by
  let δ := (stage14_rationalOrdinaryDerivation : Derivation k (RatFunc k) (RatFunc k))
  let D : Matrix (Fin d) (Fin d) (RatFunc k) →ₗ[k] _ := matrixDerivative δ
  let Q : Matrix (Fin d) (Fin d) (RatFunc k) := ↑P⁻¹
  have hQP : Q * (↑P : Matrix _ _ _) = 1 := P.inv_mul
  have hD : D Q * (↑P : Matrix _ _ _) + Q * D (↑P) = 0 := by
    have h := matrixDerivative_mul δ Q (↑P : Matrix _ _ _)
    rw [hQP, matrixDerivative_one] at h
    exact h.symm
  change D Q + Q * B = A * Q
  apply P.isUnit.mul_right_cancel
  change (D Q + Q * B) * (↑P : Matrix _ _ _) = (A * Q) * (↑P : Matrix _ _ _)
  rw [add_mul, mul_assoc Q B, ← hP, mul_add, ← add_assoc, hD,
    ← mul_assoc Q, hQP, zero_add, one_mul, mul_assoc A, hQP, mul_one]

private theorem min_radius_le_of_rationalGauge (hr : 0 < r)
    (A B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (S : K[X]) (hS : S ≠ 0) (V : Matrix (Fin d) (Fin d) K[X])
    (hClearA : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j)
    (hClearB : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) = algebraMap K[X] (RatFunc K) S * B i j)
    (P : (Matrix (Fin d) (Fin d) (RatFunc K))ˣ)
    (hP : matrixDerivative stage14_rationalOrdinaryDerivation (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _)) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U)) ≤
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr S V)) := by
  let L := CompletedGaussField K hr
  let t := CompletedGaussField.point (K := K) hr
  let ht : IsGaussPoint (K := K) r t := CompletedGaussField.isGaussPoint hr
  let τ : RatFunc K →+* L⟦X⟧ := rationalTaylorAt hr ht
  let τM : Matrix (Fin d) (Fin d) (RatFunc K) →+* Matrix (Fin d) (Fin d) L⟦X⟧ := τ.mapMatrix
  let D : Matrix (Fin d) (Fin d) L⟦X⟧ →ₗ[L] _ := matrixDerivative (PowerSeries.derivative L)
  let W := gaussPointFundamentalMatrix hr T U
  let P₀ : Matrix (Fin d) (Fin d) (RatFunc K) := ↑P
  let Pτ := τM P₀
  let Z := Pτ * W
  have hDW : D W = τM A * W :=
    gaussPointFundamentalMatrix_derivative_eq_rationalTaylor hr A T hT U hClearA
  have hDmap : D Pτ = τM (matrixDerivative stage14_rationalOrdinaryDerivation P₀) := by
    apply Matrix.ext
    intro i j
    change PowerSeries.derivative L (τ (P₀ i j)) = τ (stage14_rationalOrdinaryDerivation (P₀ i j))
    exact derivative_rationalTaylorAt (K := K) (E := L) hr (t := t) ht (P₀ i j)
  have hPt : D Pτ + Pτ * τM A = τM B * Pτ := by
    change matrixDerivative stage14_rationalOrdinaryDerivation P₀ + P₀ * A = B * P₀ at hP
    have h := congrArg τM hP
    simpa only [map_add, map_mul, ← hDmap] using h
  have hDZ : D Z = τM B * Z := by
    have hProd := matrixDerivative_mul (PowerSeries.derivative L) Pτ W
    change D Z = D Pτ * W + Pτ * D W at hProd
    rw [hProd, hDW, ← mul_assoc Pτ, ← add_mul, hPt, mul_assoc]
  have hClear : polynomialTaylorAt t S • τM B = (polynomialTaylorAt t).mapMatrix V := by
    ext i j : 1
    change polynomialTaylorAt t S * τ (B i j) = polynomialTaylorAt t (V i j)
    have h := congrArg τ (hClearB i j)
    simpa only [map_mul, τ, rationalTaylorAt_algebraMap] using h.symm
  have hZ : polynomialTaylorAt t S • formalMatrixDerivative Z =
      (polynomialTaylorAt t).mapMatrix V * Z := by
    change polynomialTaylorAt t S • D Z = _
    rw [hDZ, ← Matrix.smul_mul, hClear]
  have hWUnit : IsUnit W := formalFundamentalMatrix_isUnit _
  have hZUnit : IsUnit Z := (P.isUnit.map τM).mul hWUnit
  have hPAna : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Pτ := le_matrixPowerSeriesRadius_rationalTaylorAt hr ht P₀
  have hProd : min (r : ℝ≥0∞) (matrixPowerSeriesRadius W) ≤ matrixPowerSeriesRadius Z :=
    (min_le_min hPAna le_rfl).trans (min_le_matrixPowerSeriesRadius_mul Pτ W)
  refine le_min (min_le_left _ _) (hProd.trans ?_)
  exact le_gaussPointFundamentalMatrix_radius_of_solution hr S hS V Z hZUnit hZ

/-- The actual normalized generic matrix has the same capped radius before
and after an invertible rational change of basis satisfying `P' + P A = B P`. -/
theorem gaussPointMatrixCappedRadius_eq_of_rationalGauge (x : ℝ)
    (A B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (S : K[X]) (hS : S ≠ 0) (V : Matrix (Fin d) (Fin d) K[X])
    (hClearA : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T * A i j)
    (hClearB : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) = algebraMap K[X] (RatFunc K) S * B i j)
    (P : (Matrix (Fin d) (Fin d) (RatFunc K))ˣ)
    (hP : matrixDerivative stage14_rationalOrdinaryDerivation (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _)) :
    gaussPointMatrixCappedRadius T U x = gaussPointMatrixCappedRadius S V x := by
  let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
  exact le_antisymm (min_radius_le_of_rationalGauge hr A B T hT U S hS V hClearA hClearB P hP)
    (min_radius_le_of_rationalGauge hr B A S hS V T hT U hClearB hClearA P⁻¹
      (inverse_rationalGauge_relation A B P hP))

end GaussGauge

end EValuesFactorization
