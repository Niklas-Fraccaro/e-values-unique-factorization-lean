import EValuesFactorization.GenericGaussPointTarget
import EValuesFactorization.GenericFundamentalRadius

/-! Radius bounds from normalized solutions at arbitrary Gauss realizations. -/

noncomputable section

open StrictEUnit Polynomial
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

private theorem formalFundamentalMatrix_eq_of_initial_eq_one
    {E : Type*} [Field E] [CharZero E] {d : ℕ} (A Z : Matrix (Fin d) (Fin d) E⟦X⟧)
    (hZ₀ : (PowerSeries.constantCoeff E).mapMatrix Z = 1)
    (hZ : formalMatrixDerivative Z = A * Z) :
    Z = formalFundamentalMatrix A := by
  have hCoeff : ∀ n : ℕ, ∀ i j, PowerSeries.coeff E n (Z i j) =
      PowerSeries.coeff E n (formalFundamentalMatrix A i j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact congrArg (fun Q : Matrix (Fin d) (Fin d) E => Q i j)
          (hZ₀.trans (formalFundamentalMatrix_constantCoeff A).symm)
      | succ n =>
        have h := congrArg (fun Q : Matrix (Fin d) (Fin d) E⟦X⟧ => PowerSeries.coeff E n (Q i j)) hZ
        change PowerSeries.coeff E n (PowerSeries.derivative E (Z i j)) =
          PowerSeries.coeff E n ((A * Z) i j) at h
        rw [PowerSeries.coeff_derivative, powerSeries_matrix_mul_coeff] at h
        have hn : (n + 1 : E) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [formalFundamentalMatrix_coeff]
        apply mul_right_cancel₀ hn
        rw [h, formalFundamentalCoeff_succ_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [ih (n - k.val) (by omega) l j, formalFundamentalMatrix_coeff]
  exact Matrix.ext fun i j => PowerSeries.ext fun n => hCoeff n i j

/-- Every normalized horizontal matrix at a realizing Gauss point carries
its convergence radius to the canonical generic fundamental matrix. -/
theorem le_gaussPointFundamentalMatrix_radius_of_normalized_solution
    {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    [NontriviallyNormedField E] [Algebra K E] {d : ℕ} {r : ℝ≥0}
    (hr : 0 < r) {t : E} (ht : IsGaussPoint (K := K) r t)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (Z : Matrix (Fin d) (Fin d) E⟦X⟧)
    (hZ₀ : (PowerSeries.constantCoeff E).mapMatrix Z = 1)
    (hZ : polynomialTaylorAt t T • formalMatrixDerivative Z = (polynomialTaylorAt t).mapMatrix U * Z) :
    matrixPowerSeriesRadius Z ≤ matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) := by
  let f := algebraMap K E
  letI : CharZero E := charZero_of_injective_algebraMap f.injective
  let τ := polynomialTaylorAt (K := K) t
  let A := ordinaryPointClearedMatrix (T.map f) (U.map (Polynomial.map f)) t
  have hτ (P : K[X]) : τ P = ordinaryPointPolynomialSeries t (P.map f) := by
    change (↑(Polynomial.taylor t (P.map f)) : E⟦X⟧) = ↑(ordinaryPointPolynomialShift t (P.map f))
    rw [Polynomial.taylor_apply, ordinaryPointPolynomialShift_apply]
  have hTnz : PowerSeries.constantCoeff E (τ T) ≠ 0 := by
    intro h
    apply hT
    apply eq_zero_of_gaussNNNorm_eq_zero hr
    have h' := ht T
    rw [← constantCoeff_polynomialTaylorAt, h, nnnorm_zero] at h'
    exact h'.symm
  have hA : A = (τ T)⁻¹ • τ.mapMatrix U := by
    ext i j : 1
    change ordinaryPointPolynomialSeries t ((U i j).map f) *
      (ordinaryPointPolynomialSeries t (T.map f))⁻¹ = (τ T)⁻¹ * τ (U i j)
    rw [← hτ, ← hτ, mul_comm]
  have hDer : formalMatrixDerivative Z = A * Z := by
    change τ T • formalMatrixDerivative Z = τ.mapMatrix U * Z at hZ
    rw [hA, Matrix.smul_mul, ← hZ, smul_smul, PowerSeries.inv_mul_cancel _ hTnz, one_smul]
  rw [formalFundamentalMatrix_eq_of_initial_eq_one A Z hZ₀ hDer]
  exact (matrixPowerSeriesRadius_fundamentalMatrix_at_isGaussPoint hr ht T hT U).le

end EValuesFactorization
