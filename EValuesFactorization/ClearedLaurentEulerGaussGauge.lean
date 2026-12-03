import EValuesFactorization.TateLaurentPolynomialEval
import EValuesFactorization.GenericRationalGauge

/-! A cleared finite Laurent Euler gauge preserves the ordinary Gauss radius. -/

noncomputable section

open StrictEUnit Polynomial
open scoped NNReal ENNReal Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

/-- Include Laurent polynomials in the rational parameter field. -/
def rationalEvalFiniteLaurent : LaurentPolynomial K →+* RatFunc K :=
  LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

omit [CharZero K] in
private theorem rationalEvalFiniteLaurent_toLaurent (p : K[X]) :
    rationalEvalFiniteLaurent (Polynomial.toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  have h : rationalEvalFiniteLaurent.comp Polynomial.toLaurent = algebraMap K[X] (RatFunc K) := by
    apply Polynomial.ringHom_ext
    · intro a
      change rationalEvalFiniteLaurent (Polynomial.toLaurent (Polynomial.C a)) = _
      rw [Polynomial.toLaurent_C, rationalEvalFiniteLaurent, LaurentPolynomial.eval₂_C,
        IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
      rfl
    · change rationalEvalFiniteLaurent (Polynomial.toLaurent Polynomial.X) = _
      rw [Polynomial.toLaurent_X, rationalEvalFiniteLaurent, LaurentPolynomial.eval₂_T,
        zpow_one, Units.val_mk0, RatFunc.algebraMap_X]
  exact RingHom.congr_fun h p

omit [CharZero K] in
private theorem rationalEvalFiniteLaurent_euler (p : LaurentPolynomial K) :
    rationalEvalFiniteLaurent (finiteLaurentEuler p) =
      RatFunc.X * stage14_rationalOrdinaryDerivation (rationalEvalFiniteLaurent p) := by
  let ψ : LaurentPolynomial K →+* RatFunc K := rationalEvalFiniteLaurent
  let D : Derivation K (RatFunc K) (RatFunc K) := stage14_rationalOrdinaryDerivation
  let a := algebraMap K (RatFunc K)
  let x : RatFunc K := RatFunc.X
  have hx : D x = 1 := by
    change stage14_rationalOrdinaryDerivation (RatFunc.X : RatFunc K) = 1
    rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial, Polynomial.derivative_X, map_one]
  have hEval (c : K) (n : ℤ) :
      ψ (LaurentPolynomial.C c * LaurentPolynomial.T n) = a c * x ^ n := by
    change LaurentPolynomial.eval₂ a (Units.mk0 x RatFunc.X_ne_zero)
      (LaurentPolynomial.C c * LaurentPolynomial.T n) = _
    rw [LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hAdd : finiteLaurentEuler (p + q) = finiteLaurentEuler p + finiteLaurentEuler q := by
      ext n
      change (n : K) * (p + q) n = (n : K) * p n + (n : K) * q n
      rw [Finsupp.add_apply, mul_add]
    change ψ (finiteLaurentEuler (p + q)) = x * D (ψ (p + q))
    rw [hAdd, ψ.map_add, ψ.map_add, D.map_add, mul_add]
    exact congrArg₂ (· + ·) hp hq
  | C_mul_T n c =>
    have hMon : finiteLaurentEuler (LaurentPolynomial.C c * LaurentPolynomial.T n) =
        LaurentPolynomial.C ((n : K) * c) * LaurentPolynomial.T n := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
      ext m
      change (m : K) * Finsupp.single n c m = Finsupp.single n ((n : K) * c) m
      by_cases h : n = m
      · subst m
        simp only [Finsupp.single_eq_same]
      · simp only [Finsupp.single_eq_of_ne h, mul_zero]
    have hPow : x ^ (n - 1) * x = x ^ n := by
      calc
        _ = x ^ (n - 1) * x ^ (1 : ℤ) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ RatFunc.X_ne_zero, sub_add_cancel]
    change ψ (finiteLaurentEuler (LaurentPolynomial.C c * LaurentPolynomial.T n)) =
      x * D (ψ (LaurentPolynomial.C c * LaurentPolynomial.T n))
    rw [hMon, hEval, hEval, D.leibniz, D.map_algebraMap, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, D.leibniz_zpow, hx]
    simp only [smul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul (RatFunc K), a.map_mul, map_intCast]
    rw [← hPow]
    ring

section Gauss

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] {d : ℕ}

/-- Multiplying both sides of the polynomial clearing by the same nonzero
factor preserves the normalized Gauss radius. -/
theorem gaussPointMatrixCappedRadius_eq_clearing_mul
    (x : ℝ) (T S : L[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U : Matrix (Fin d) (Fin d) L[X]) :
    gaussPointMatrixCappedRadius T U x = gaussPointMatrixCappedRadius (T * S) (S • U) x := by
  let I := algebraMap L[X] (RatFunc L)
  let W := (Matrix.scalar (Fin d) ((I T)⁻¹)) * I.mapMatrix U
  have hClear (i j : Fin d) : I (U i j) = I T * W i j := by
    change I (U i j) = I T * ((Matrix.diagonal (fun _ : Fin d => (I T)⁻¹)) * I.mapMatrix U) i j
    rw [Matrix.diagonal_mul]
    change I (U i j) = I T * ((I T)⁻¹ * I (U i j))
    rw [← mul_assoc, mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hT), one_mul]
  have hClear' (i j : Fin d) : I ((S • U) i j) = I (T * S) * W i j := by
    change I (S * U i j) = I (T * S) * W i j
    rw [I.map_mul, I.map_mul, mul_comm (I T), mul_assoc, ← hClear]
  refine gaussPointMatrixCappedRadius_eq_of_rationalGauge x W W T hT U (T * S)
    (mul_ne_zero hT hS) (S • U) hClear hClear' 1 ?_
  rw [Units.val_one, matrixDerivative_one, zero_add, one_mul, mul_one]

set_option maxHeartbeats 1300000 in
/-- A cleared Euler gauge over Laurent polynomials preserves the capped
ordinary Gauss radius. Converting Euler to ordinary differentiation
multiplies the common clearing by the coordinate. -/
theorem gaussPointMatrixCappedRadius_eq_of_clearedLaurentEulerGauge
    (x : ℝ) (T : L[X]) (hT : T ≠ 0) (U V : Matrix (Fin d) (Fin d) L[X])
    (P : (Matrix (Fin d) (Fin d) (LaurentPolynomial L))ˣ)
    (hGauge : let P₀ : Matrix (Fin d) (Fin d) (LaurentPolynomial L) := P
      Polynomial.toLaurent T • P₀.map finiteLaurentEuler + P₀ * Polynomial.toLaurent.mapMatrix V =
        Polynomial.toLaurent.mapMatrix U * P₀) :
    gaussPointMatrixCappedRadius (T * Polynomial.X) U x =
      gaussPointMatrixCappedRadius (T * Polynomial.X) V x := by
  let D : Derivation L (RatFunc L) (RatFunc L) := stage14_rationalOrdinaryDerivation
  let I := algebraMap L[X] (RatFunc L)
  let ψ : LaurentPolynomial L →+* RatFunc L := rationalEvalFiniteLaurent
  let Ψ : Matrix (Fin d) (Fin d) (LaurentPolynomial L) →+* Matrix (Fin d) (Fin d) (RatFunc L) := ψ.mapMatrix
  let P₀ : Matrix (Fin d) (Fin d) (LaurentPolynomial L) := P
  let W := Units.map Ψ.toMonoidHom P
  let W₀ : Matrix (Fin d) (Fin d) (RatFunc L) := W
  let t := T * Polynomial.X
  let s := I t
  let S : RatFunc L →+* Matrix (Fin d) (Fin d) (RatFunc L) := Matrix.scalar (Fin d)
  let A := S s⁻¹ * I.mapMatrix U
  let B := S s⁻¹ * I.mapMatrix V
  have ht : t ≠ 0 := mul_ne_zero hT Polynomial.X_ne_zero
  have hs : s ≠ 0 := RatFunc.algebraMap_ne_zero ht
  have hPole : I T * RatFunc.X = s := by
    change I T * RatFunc.X = I (T * Polynomial.X)
    rw [← RatFunc.algebraMap_X, I.map_mul]
  have hPoly (B : Matrix (Fin d) (Fin d) L[X]) : Ψ (Polynomial.toLaurent.mapMatrix B) = I.mapMatrix B :=
    Matrix.ext fun i j => rationalEvalFiniteLaurent_toLaurent (B i j)
  have hE : Ψ (P₀.map finiteLaurentEuler) = S RatFunc.X * matrixDerivative D W₀ := by
    apply Matrix.ext
    intro i j
    change (Ψ (P₀.map finiteLaurentEuler)) i j =
      (Matrix.diagonal (fun _ : Fin d => (RatFunc.X : RatFunc L)) * matrixDerivative D W₀) i j
    rw [Matrix.diagonal_mul, matrixDerivative_apply]
    change ψ (finiteLaurentEuler (P₀ i j)) = RatFunc.X * D (ψ (P₀ i j))
    exact rationalEvalFiniteLaurent_euler (P₀ i j)
  have hSmul (C : Matrix (Fin d) (Fin d) (LaurentPolynomial L)) :
      Ψ (Polynomial.toLaurent T • C) = S (I T) * Ψ C := by
    apply Matrix.ext
    intro i j
    change (Ψ (Polynomial.toLaurent T • C)) i j = (Matrix.diagonal (fun _ : Fin d => I T) * Ψ C) i j
    rw [Matrix.diagonal_mul]
    change ψ (Polynomial.toLaurent T * C i j) = I T * ψ (C i j)
    rw [ψ.map_mul, rationalEvalFiniteLaurent_toLaurent]
  change Polynomial.toLaurent T • P₀.map finiteLaurentEuler + P₀ * Polynomial.toLaurent.mapMatrix V =
    Polynomial.toLaurent.mapMatrix U * P₀ at hGauge
  have h := congrArg Ψ hGauge
  rw [Ψ.map_add, Ψ.map_mul, Ψ.map_mul, hPoly, hPoly, hSmul, hE, ← mul_assoc,
    ← S.map_mul, hPole] at h
  change S s * matrixDerivative D W₀ + W₀ * I.mapMatrix V = I.mapMatrix U * W₀ at h
  have hInv : S s⁻¹ * S s = 1 := by rw [← S.map_mul, inv_mul_cancel₀ hs, S.map_one]
  have hComm : S s⁻¹ * W₀ = W₀ * S s⁻¹ := by
    ext i j : 1
    change (Matrix.diagonal (fun _ : Fin d => s⁻¹) * W₀) i j =
      (W₀ * Matrix.diagonal (fun _ : Fin d => s⁻¹)) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hTransport : matrixDerivative D W₀ + W₀ * B = A * W₀ := by
    calc
      matrixDerivative D W₀ + W₀ * B =
          S s⁻¹ * (S s * matrixDerivative D W₀ + W₀ * I.mapMatrix V) := by
        change matrixDerivative D W₀ + W₀ * (S s⁻¹ * I.mapMatrix V) = _
        rw [mul_add, ← mul_assoc (S s⁻¹) (S s), hInv, one_mul,
          ← mul_assoc (S s⁻¹) W₀, hComm, mul_assoc]
      _ = S s⁻¹ * (I.mapMatrix U * W₀) := congrArg (S s⁻¹ * ·) h
      _ = A * W₀ := (mul_assoc _ _ _).symm
  have hClear (M : Matrix (Fin d) (Fin d) L[X]) (i j : Fin d) :
      I (M i j) = s * (S s⁻¹ * I.mapMatrix M) i j := by
    change I (M i j) = s * (Matrix.diagonal (fun _ : Fin d => s⁻¹) * I.mapMatrix M) i j
    rw [Matrix.diagonal_mul]
    change I (M i j) = s * (s⁻¹ * I (M i j))
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  exact (gaussPointMatrixCappedRadius_eq_of_rationalGauge x B A t ht V t ht U
    (hClear V) (hClear U) W hTransport).symm

end Gauss

end EValuesFactorization
