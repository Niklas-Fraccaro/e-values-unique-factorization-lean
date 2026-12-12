import EValuesFactorization.RationalFourierLogRow
import FiniteLogMatrixExponential

/-! The Laurent Euler equation of the source frame read from its first two log modes. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "C" => (HahnSeries.C : K →+* S)

local instance : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective

/-- The coefficients in the finite logarithmic exponential are the powers
of the constant logarithmic generator divided by factorials. -/
theorem sourceLogFrame_coeff_of_finiteLogMatrixExponential
    (Y : Matrix ι ι S) (N : Matrix ι ι K) (hNil : IsNilpotent N) (n : ℕ) :
    (Y.map Polynomial.C * finiteLogMatrixExponential (C.mapMatrix N)).map (fun f => f.coeff n) =
      Y * C.mapMatrix ((n.factorial : K)⁻¹ • N ^ n) := by
  have hNil' : IsNilpotent (C.mapMatrix N : Matrix ι ι S) := hNil.map C.mapMatrix
  have hCoeffMap : C.mapMatrix ((n.factorial : K)⁻¹ • N ^ n) =
      (n.factorial : S)⁻¹ • (C.mapMatrix N : Matrix ι ι S) ^ n := by
    rw [← map_pow (C.mapMatrix (m := ι))]
    apply Matrix.ext
    intro i j
    change C ((n.factorial : K)⁻¹ * (N ^ n) i j) =
      (n.factorial : S)⁻¹ * C ((N ^ n) i j)
    rw [map_mul, map_inv₀, map_natCast]
  rw [hCoeffMap, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff]
  simp only [Matrix.map_apply, Polynomial.coeff_C_mul, finiteLogMatrixExponential_coeff _ hNil',
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Multiplication by the Laurent coordinate turns the ordinary logarithmic
source equation into the Euler equation of the same polynomial log entry. -/
theorem rationalFourierSourceEntry_iff_logEuler
    (A : Matrix ι ι (LaurentPolynomial K)) (a : ι → K) (p : Matrix ι ι P) (i j : ι) :
    (generalizedLogOrdinaryDerivative (a j) (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i) ↔
    logPolynomialEuler 1 (p i j) + Polynomial.C (C (a j)) * p i j =
      ∑ l, Polynomial.C (single (1 : ℤ) 1 * laurentPolynomialToSeries (A l i)) * p l j := by
  let e := logPolynomialToCoefficientSeries (K := K)
  let j₀ := logLaurentCoefficientMap (K := K)
  let x : S := single (1 : ℤ) 1
  have hX : j₀ x = single (1 : ℤ) (1 : K[X]) := by
    simp only [x, j₀, logLaurentCoefficientMap_single, map_one]
  have hScalar : logPolynomialToCoefficientSeries (Polynomial.C (C (a j))) * e (p i j) =
      a j • e (p i j) := by
    rw [logPolynomialToCoefficientSeries_C, HahnSeries.C_apply, logLaurentCoefficientMap_single,
      laurentCoefficient_smul_eq_mul]
  have hLeft : j₀ x * generalizedLogOrdinaryDerivative (a j) (e (p i j)) =
      e (logPolynomialEuler 1 (p i j) + Polynomial.C (C (a j)) * p i j) := by
    rw [hX, generalizedLogOrdinaryDerivative, ← mul_assoc, single_mul_single, mul_one,
      show (1 : ℤ) + -1 = 0 by decide, single_zero_one, one_mul, twistedLogCoefficientEuler_formula,
      map_add, logPolynomialToCoefficientSeries_euler, map_mul, hScalar]
  have hRight :
      j₀ x * ((fun l => e (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i =
        e (∑ l, Polynomial.C (x * laurentPolynomialToSeries (A l i)) * p l j) := by
    rw [hX]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, map_sum,
      map_mul, e, logPolynomialToCoefficientSeries_C]
    apply Finset.sum_congr rfl
    intro l _
    change (single (1 : ℤ) (1 : K[X])) * (e (p l j) * j₀ (laurentPolynomialToSeries (A l i))) =
      j₀ x * j₀ (laurentPolynomialToSeries (A l i)) * e (p l j)
    rw [hX, mul_comm (e (p l j)), mul_assoc]
  constructor
  · intro h
    apply logPolynomialToCoefficientSeries_injective
    exact hLeft.symm.trans ((congrArg (j₀ x * ·) h).trans hRight)
  · intro h
    apply mul_left_cancel₀ (show j₀ x ≠ 0 by rw [hX]; exact single_ne_zero one_ne_zero)
    exact hLeft.trans ((congrArg e h).trans hRight.symm)

/-- Mode one supplies the logarithmic residue. Mode zero of the source
equation, multiplied by the Laurent coordinate, gives the Euler equation
of the same Laurent prefactor in the original basis. -/
theorem rationalFourierSourcePrefactor_laurentEuler
    (A : Matrix ι ι (LaurentPolynomial K)) (a : ι → K) (p : Matrix ι ι P)
    (hSource : ∀ j i, generalizedLogOrdinaryDerivative (a j)
        (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i)
    (Y : Matrix ι ι S) (hZero : Y = p.map fun f => f.coeff 0)
    (N : Matrix ι ι K) (hOne : p.map (fun f => f.coeff 1) = Y * C.mapMatrix N) :
    Y.map laurentEuler + Y * C.mapMatrix (Matrix.diagonal a + N) =
      laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ) *
        Y := by
  let x : S := single (1 : ℤ) 1
  let B (i j : ι) := x * laurentPolynomialToSeries (A j i)
  have hEq (i j : ι) : logPolynomialEuler 1 (p i j) + Polynomial.C (C (a j)) * p i j =
      ∑ l, Polynomial.C (B i l) * p l j :=
    (rationalFourierSourceEntry_iff_logEuler A a p i j).mp (hSource j i)
  have hDiagonal : C.mapMatrix (Matrix.diagonal a) = Matrix.diagonal (fun j => C (a j)) :=
    Matrix.diagonal_map (map_zero C)
  have hA (i j : ι) :
      (laurentPolynomialToSeries.toRingHom.mapMatrix
        ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ)) i j = B i j := by
    change laurentPolynomialToSeries (LaurentPolynomial.T 1 * A j i) = _
    rw [map_mul, show laurentPolynomialToSeries (LaurentPolynomial.T 1 : LaurentPolynomial K) = x
      from laurentPolynomialToSeries_single 1 1]
  have hZero' (i j : ι) : (p i j).coeff 0 = Y i j :=
    (congrArg (fun M : Matrix ι ι S => M i j) hZero).symm
  have hOne' (i j : ι) : (p i j).coeff 1 = (Y * C.mapMatrix N : Matrix ι ι S) i j :=
    congrArg (fun M : Matrix ι ι S => M i j) hOne
  apply Matrix.ext
  intro i j
  rw [map_add C.mapMatrix, Matrix.mul_add, hDiagonal, Matrix.add_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.mul_diagonal]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [hA]
  have hCoeff : laurentEuler (Y i j) + (Y * C.mapMatrix N : Matrix ι ι S) i j +
      C (a j) * Y i j = ∑ l, B i l * Y l j := by
    have h := congrArg (fun f : P => f.coeff 0) (hEq i j)
    simpa only [Polynomial.coeff_add, logPolynomialEuler_coeff,
      Nat.zero_add, Nat.cast_zero, Nat.cast_one, zero_add, mul_one, single_zero_one, one_mul,
      Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, hZero', hOne'] using h
  rwa [mul_comm (C (a j)), add_right_comm, add_assoc] at hCoeff

set_option maxHeartbeats 1650000 in
/-- The origin Euler equation of a Laurent prefactor supplies the full
Fourier source equation after adjoining the finite logarithmic exponential. -/
theorem rationalFourierSource_of_laurentEuler
    (A : Matrix ι ι (LaurentPolynomial K)) (a : ι → K) (Y : Matrix ι ι S)
    (N : Matrix ι ι K) (hN : IsNilpotent N) (hComm : Commute N (Matrix.diagonal a))
    (hY : Y.map laurentEuler + Y * C.mapMatrix (Matrix.diagonal a + N) =
      laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ) * Y) :
    let p := Y.map Polynomial.C * finiteLogMatrixExponential (C.mapMatrix N)
    ∀ j i, generalizedLogOrdinaryDerivative (a j) (logPolynomialToCoefficientSeries (p i j)) =
      ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i := by
  let p := Y.map Polynomial.C * finiteLogMatrixExponential (C.mapMatrix N)
  let D : Matrix ι ι S := (C : K →+* S).mapMatrix (Matrix.diagonal a)
  let B : Matrix ι ι S :=
    laurentPolynomialToSeries.toRingHom.mapMatrix ((LaurentPolynomial.T 1 : LaurentPolynomial K) • Aᵀ)
  let R (n : ℕ) : Matrix ι ι S := (C : K →+* S).mapMatrix ((n.factorial : K)⁻¹ • N ^ n)
  have hCoeff (n : ℕ) (i j : ι) : (p i j).coeff n = (Y * R n) i j :=
    congrArg (fun Q : Matrix ι ι S => Q i j) (sourceLogFrame_coeff_of_finiteLogMatrixExponential Y N hN n)
  have hD : D = Matrix.diagonal (fun j => C (a j)) := Matrix.diagonal_map (map_zero C)
  have hB (i j : ι) : B i j = single (1 : ℤ) 1 * laurentPolynomialToSeries (A j i) := by
    change laurentPolynomialToSeries (LaurentPolynomial.T 1 * A j i) = _
    rw [map_mul, show laurentPolynomialToSeries (LaurentPolynomial.T 1 : LaurentPolynomial K) =
      single (1 : ℤ) 1 from laurentPolynomialToSeries_single 1 1]
  have hDerivative (n : ℕ) : (Y * R n).map laurentEuler = Y.map laurentEuler * R n := by
    apply Matrix.ext
    intro i j
    change laurentEulerLinear (k := K) (∑ l, Y i l * C (((n.factorial : K)⁻¹ • N ^ n) l j)) = _
    simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul,
      Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply, R]
    apply Finset.sum_congr rfl
    intro l _
    have hc (x : K) : laurentEuler (C x) = 0 := by
      simpa only [laurentEulerDerivation_apply, LaurentSeries.algebraMap_apply] using
        (laurentEulerDerivation (k := K)).map_algebraMap x
    rw [hc, mul_zero, add_zero]
  have hDR (n : ℕ) : Commute D (R n) := (hComm.symm.pow_right n).smul_right
    ((n.factorial : K)⁻¹) |>.map C.mapMatrix
  have hNext (n : ℕ) : ((n + 1 : ℕ) : S) • R (n + 1) = C.mapMatrix N * R n := by
    let m : K := (n + 1 : ℕ)
    have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hScalar : m * (((n + 1).factorial : ℕ) : K)⁻¹ = (n.factorial : K)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
      change m * ((n.factorial : K)⁻¹ * m⁻¹) = _
      rw [mul_left_comm, mul_inv_cancel₀ hm, mul_one]
    have hMatrix : m • ((((n + 1).factorial : ℕ) : K)⁻¹ • N ^ (n + 1)) =
        N * ((n.factorial : K)⁻¹ • N ^ n) := by
      rw [smul_smul, hScalar, pow_succ', Matrix.mul_smul]
    have hMap (c : K) (T : Matrix ι ι K) : (C : K →+* S).mapMatrix (c • T) =
        (C : K →+* S) c • (C : K →+* S).mapMatrix T := by
      ext i j : 1
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    simpa only [R, hMap, map_natCast, map_mul, m] using
      congrArg (fun T : Matrix ι ι K => (C : K →+* S).mapMatrix T) hMatrix
  have hEq (n : ℕ) : (Y * R n).map laurentEuler + ((n + 1 : ℕ) : S) • (Y * R (n + 1)) +
      (Y * R n) * D = B * (Y * R n) := by
    rw [hDerivative, ← Matrix.mul_smul, hNext]
    have hY' : Y.map laurentEuler + Y * C.mapMatrix N + Y * D = B * Y := by
      simpa only [D, B, map_add, Matrix.mul_add, add_left_comm, add_comm, add_assoc] using hY
    calc
      _ = (Y.map laurentEuler + Y * C.mapMatrix N + Y * D) * R n := by
        simp only [add_mul, mul_assoc, (hDR n).eq]
      _ = _ := by rw [hY', mul_assoc]
  change ∀ j i, generalizedLogOrdinaryDerivative (a j) (logPolynomialToCoefficientSeries (p i j)) =
    ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ* A.map logLaurentPolynomialEmbedding) i
  intro j i
  apply (rationalFourierSourceEntry_iff_logEuler A a p i j).mpr
  apply Polynomial.ext
  intro n
  have he := congrArg (fun Q : Matrix ι ι S => Q i j) (hEq n)
  change ((Y * R n).map laurentEuler + ((n + 1 : ℕ) : S) • (Y * R (n + 1)) +
    (Y * R n) * D) i j = (B * (Y * R n)) i j at he
  rw [Matrix.add_apply, hD, Matrix.mul_diagonal] at he
  simpa only [Polynomial.coeff_add, logPolynomialEuler_coeff, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul, hCoeff, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.mul_apply, hB, smul_eq_mul, mul_comm (C (a j)), one_mul, single_zero_one,
    Nat.cast_add, Nat.cast_one, mul_comm ((n : S) + 1)] using he

end EValuesFactorization
