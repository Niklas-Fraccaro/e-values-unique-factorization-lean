import EValuesFactorization.GenericRationalPullback
import EValuesFactorization.ReciprocalGaussPoint
import EValuesFactorization.DworkRobbaDivisibility
import EValuesFactorization.RationalFourierLaurentFrame

/-! Generic radius comparison under a fixed reciprocal power coordinate. -/

noncomputable section

open StrictEUnit Polynomial
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

private theorem gaussNNNorm_one_X_pow (n : ℕ) : gaussNNNorm 1 ((X : K[X]) ^ n) = 1 := by
  have hX : gaussNNNorm 1 (X : K[X]) = 1 := by
    simp [gaussNNNorm, Polynomial.support_X one_ne_zero]
  induction n with
  | zero => rw [pow_zero, ← Polynomial.C_1, gaussNNNorm_C, nnnorm_one]
  | succ n ih => rw [pow_succ, gaussNNNorm_mul zero_lt_one, ih, hX, mul_one]

/-- The logarithmic derivative of the reciprocal power coordinate. -/
theorem rationalOrdinaryDerivation_reciprocalPower_mul_X {F : Type*} [Field F] (m : ℕ) (hm : 0 < m) :
    (RatFunc.X : RatFunc F) * stage14_rationalOrdinaryDerivation (((RatFunc.X : RatFunc F) ^ m)⁻¹) =
      -(m : RatFunc F) * ((RatFunc.X : RatFunc F) ^ m)⁻¹ := by
  let x : RatFunc F := RatFunc.X
  let D : Derivation F (RatFunc F) (RatFunc F) := stage14_rationalOrdinaryDerivation
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hD : D x = 1 := by
    change stage14_rationalOrdinaryDerivation (RatFunc.X : RatFunc F) = 1
    rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial, Polynomial.derivative_X, map_one]
  have hPow : x * x ^ (m - 1) = x ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hm)]
  change x * D ((x ^ m)⁻¹) = _
  rw [D.leibniz_inv, D.leibniz_pow, hD, smul_eq_mul, smul_eq_mul, mul_one, nsmul_eq_mul]
  calc
    _ = -(m : RatFunc F) * ((x ^ m)⁻¹ ^ 2 * (x * x ^ (m - 1))) := by ring
    _ = _ := by
      rw [hPow, pow_two, mul_assoc ((x ^ m)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

/-- In the coordinate `X ↦ X⁻ᵐ` the generic radius of a cleared
connection cannot decrease at the unit Gauss point. -/
theorem gaussPointMatrixCappedRadius_le_of_reciprocalPowerPullback
    (m : ℕ) (hm : 0 < m) (σ : RatFunc K →ₐ[K] RatFunc K)
    (hX : σ RatFunc.X = ((RatFunc.X : RatFunc K) ^ m)⁻¹)
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hChange : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) * σ (algebraMap K[X] (RatFunc K) T) =
      algebraMap K[X] (RatFunc K) S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) *
        σ (algebraMap K[X] (RatFunc K) (U i j))) :
    gaussPointMatrixCappedRadius T U 0 ≤ gaussPointMatrixCappedRadius S V 0 := by
  let e := algebraMap K[X] (RatFunc K)
  let hρ : (0 : ℝ≥0) < 1 := zero_lt_one
  let E := UnitGaussTarget K
  let τ := unitGaussRationalTaylor (K := K)
  let θ := (PowerSeries.constantCoeff E).comp τ
  let t := CompletedGaussField.point (K := K) hρ
  have ht := CompletedGaussField.isGaussPoint (K := K) hρ
  have hθ : θ RatFunc.X = t := by
    change PowerSeries.constantCoeff E (rationalTaylorAt hρ ht (RatFunc.X : RatFunc K)) = t
    rw [← RatFunc.algebraMap_X, rationalTaylorAt_algebraMap, constantCoeff_polynomialTaylorAt,
      Polynomial.eval₂_X]
  have hGauss : IsGaussPoint (K := K) 1 (θ (σ RatFunc.X)) := by
    rw [hX, map_inv₀, map_pow, hθ]
    exact (ht.pow_unit hm).inv_unit
  have hDiv : σ RatFunc.X = e 1 / e (X ^ m) := by
    rw [hX, map_one, map_pow, RatFunc.algebraMap_X, one_div]
  have hIntegral (n : ℕ) : ‖PowerSeries.coeff E n (τ (σ RatFunc.X))‖ ≤ 1 := by
    rw [hDiv]
    exact norm_coeff_rationalTaylorAt_div_le_one ht (X ^ m) 1 (gaussNNNorm_one_X_pow m)
      ((gaussNNNorm_C 1 (1 : K)).trans nnnorm_one).le n
  exact gaussPointMatrixCappedRadius_le_of_rationalPullback σ hGauss hIntegral T S hT hS U V hChange

/-- The Euler connection in the reciprocal power coordinate includes the
logarithmic derivative of its defining substitution. -/
theorem rationalFourierEulerMatrix_scaled_apply {F : Type*} [Field F]
    (m : ℕ) (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) (RatFunc F)) (i j : Fin d) :
    ((m : F) • rationalFourierEulerMatrix m hm B) i j =
      (-(m : RatFunc F) * rationalFourierReciprocal m hm RatFunc.X) *
        rationalFourierReciprocal m hm (B i j) := by
  rw [Matrix.smul_apply, Algebra.smul_def, map_natCast, rationalFourierEulerMatrix, Matrix.map_apply,
    rationalFourierReciprocal_X]
  ring

/-- The original Fourier connection bounds the generic defect of the Euler
matrix in the reciprocal power coordinate, after dividing the latter by
the new coordinate for ordinary differentiation. -/
theorem gaussPointMatrixCappedRadius_le_of_rationalFourierEulerMatrix
    (m : ℕ) (hm : m ≠ 0) (B : Matrix (Fin d) (Fin d) (RatFunc K))
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hOriginal : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * B i j)
    (hEuler : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) =
      algebraMap K[X] (RatFunc K) S * ((m : K) • rationalFourierEulerMatrix m hm B) i j) :
    gaussPointMatrixCappedRadius T U 0 ≤ gaussPointMatrixCappedRadius (S * X) V 0 := by
  let e := algebraMap K[X] (RatFunc K)
  let σ := rationalFourierReciprocal (K := K) m hm
  let x : RatFunc K := RatFunc.X
  have hX : σ x = (x ^ m)⁻¹ := rationalFourierReciprocal_X m hm
  have hD : x * stage14_rationalOrdinaryDerivation (σ x) = -(m : RatFunc K) * σ x := by
    rw [hX]
    exact rationalOrdinaryDerivation_reciprocalPower_mul_X m (Nat.pos_of_ne_zero hm)
  refine gaussPointMatrixCappedRadius_le_of_reciprocalPowerPullback m (Nat.pos_of_ne_zero hm)
    σ hX T (S * X) hT (mul_ne_zero hS X_ne_zero) U V ?_
  intro i j
  have hE : ((m : K) • rationalFourierEulerMatrix m hm B) i j =
      (-(m : RatFunc K) * σ x) * σ (B i j) :=
    rationalFourierEulerMatrix_scaled_apply m hm B i j
  change e (V i j) * σ (e T) = e (S * X) * stage14_rationalOrdinaryDerivation (σ x) * σ (e (U i j))
  rw [hEuler, hE, ← hD, hOriginal, map_mul, map_mul, RatFunc.algebraMap_X]
  ring

end EValuesFactorization
