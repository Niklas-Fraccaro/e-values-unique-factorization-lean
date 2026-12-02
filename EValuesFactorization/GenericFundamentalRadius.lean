import EValuesFactorization.GenericConnectionCoefficients
import EValuesFactorization.GenericODESolution
import FundamentalMatrixConstants

/-! Analytic solutions at a Gauss point give radius bounds for the pinned
normalized fundamental matrix with the same polynomial clearing. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {d : ℕ} {r : ℝ≥0}

/-- A constant formal series has infinite ordinary radius. -/
theorem powerSeriesRadius_C {L : Type*} [NontriviallyNormedField L] (a : L) :
    powerSeriesRadius (PowerSeries.C L a) = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
  simp [PowerSeries.coeff_C, Nat.ne_of_gt (Nat.succ_le_iff.mp hn)]

/-- Every invertible horizontal matrix gives its ordinary radius bound to the
normalized fundamental matrix at the same Gauss point. -/
theorem le_gaussPointFundamentalMatrix_radius_of_solution
    (hr : 0 < r) (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (Z : Matrix (Fin d) (Fin d) (CompletedGaussField K hr)⟦X⟧) (hUnit : IsUnit Z)
    (hZ : polynomialTaylorAt (CompletedGaussField.point (K := K) hr) T • formalMatrixDerivative Z =
      (polynomialTaylorAt (CompletedGaussField.point (K := K) hr)).mapMatrix U * Z) :
    matrixPowerSeriesRadius Z ≤ matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) := by
  let L := CompletedGaussField K hr
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let t := CompletedGaussField.point (K := K) hr
  let τ : K[X] →+* L⟦X⟧ := polynomialTaylorAt t
  let A := ordinaryPointClearedMatrix (T.map (algebraMap K L)) (U.map (Polynomial.map (algebraMap K L))) t
  let W := formalFundamentalMatrix A
  have hτ (P : K[X]) : τ P = ordinaryPointPolynomialSeries t (P.map (algebraMap K L)) := by
    change (↑(Polynomial.taylor t (P.map (algebraMap K L))) : L⟦X⟧) =
      ↑(ordinaryPointPolynomialShift t (P.map (algebraMap K L)))
    rw [Polynomial.taylor_apply, ordinaryPointPolynomialShift_apply]
  have hTc : PowerSeries.constantCoeff L (τ T) ≠ 0 := by
    intro hz
    apply hT
    apply eq_zero_of_gaussNNNorm_eq_zero hr
    rw [← CompletedGaussField.isGaussPoint hr T, ← constantCoeff_polynomialTaylorAt, hz, nnnorm_zero]
  have hTi : (τ T)⁻¹ * τ T = 1 := PowerSeries.inv_mul_cancel (τ T) hTc
  have hA : A = (τ T)⁻¹ • τ.mapMatrix U := by
    ext i j : 1
    change ordinaryPointPolynomialSeries t ((U i j).map (algebraMap K L)) *
      (ordinaryPointPolynomialSeries t (T.map (algebraMap K L)))⁻¹ = (τ T)⁻¹ * τ (U i j)
    rw [← hτ, ← hτ, mul_comm]
  have hDZ : matrixDerivative (PowerSeries.derivative L) Z = A * Z := by
    change formalMatrixDerivative Z = A * Z
    change τ T • formalMatrixDerivative Z = τ.mapMatrix U * Z at hZ
    rw [hA, Matrix.smul_mul, ← hZ, smul_smul, hTi, one_smul]
  obtain ⟨z, rfl⟩ := hUnit
  have hDW : matrixDerivative (PowerSeries.derivative L) W = A * W :=
    formalFundamentalMatrix_derivative A
  let D : Matrix (Fin d) (Fin d) L⟦X⟧ := (↑z⁻¹ : Matrix (Fin d) (Fin d) L⟦X⟧) * W
  have hD : matrixDerivative (PowerSeries.derivative L) D = 0 :=
    fundamental_matrix_transition_constant (PowerSeries.derivative L) A z W hDZ hDW
  have hConst : D = (PowerSeries.C L).mapMatrix ((PowerSeries.constantCoeff L).mapMatrix D) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.derivative.ext
    · have h := congrArg (fun M : Matrix (Fin d) (Fin d) L⟦X⟧ => M i j) hD
      simpa only [matrixDerivative_apply, Matrix.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, PowerSeries.derivative_C] using h
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hTop : matrixPowerSeriesRadius D = ⊤ := by
    apply top_unique
    refine le_iInf fun i => le_iInf fun j => ?_
    rw [congrArg (fun M : Matrix (Fin d) (Fin d) L⟦X⟧ => M i j) hConst]
    exact le_of_eq (powerSeriesRadius_C _).symm
  have hProd : (z : Matrix (Fin d) (Fin d) L⟦X⟧) * D = W := by
    change (z : Matrix (Fin d) (Fin d) L⟦X⟧) * ((↑z⁻¹ : Matrix (Fin d) (Fin d) L⟦X⟧) * W) = W
    rw [← mul_assoc, z.mul_inv, one_mul]
  have hBound := min_le_matrixPowerSeriesRadius_mul (z : Matrix (Fin d) (Fin d) L⟦X⟧) D
  rw [hTop, min_eq_left le_top, hProd] at hBound
  exact hBound

end EValuesFactorization
