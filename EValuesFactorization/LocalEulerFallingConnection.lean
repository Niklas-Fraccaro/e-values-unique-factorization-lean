import EValuesFactorization.TateDiskDivision
import EValuesFactorization.TateDiskRestriction
import EValuesFactorization.TateEulerFallingConnection
import FundamentalMatrixConstants

/-! Falling Euler connections in a disk centered at a translated point. -/

noncomputable section

open Polynomial
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {s : ℝ≥0} [Fact (0 < s)] {d : ℕ}

private theorem derivative_mul (f g : TateDisk K s) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  apply taylor_injective s
  simp only [taylor_derivative, map_mul, map_add, Derivation.leibniz, smul_eq_mul]
  ring

omit [CompleteSpace K] in
private theorem derivative_localEulerCoordinate_pow (t : K) (n : ℕ) :
    derivative (ofPolynomial (r := s) (X + C t) ^ n) =
      (n : TateDisk K s) * ofPolynomial (r := s) (X + C t) ^ (n - 1) := by
  rw [← map_pow]
  change derivative ((show GaussPolynomial K s from (X + C t) ^ n) : TateDisk K s) = _
  rw [derivative_coe]
  change ofPolynomial (r := s) (((X + C t) ^ n).derivative) = _
  simp only [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, mul_one, map_mul, map_pow, map_natCast]

private theorem matrix_derivative_mul (A B : Matrix (Fin d) (Fin d) (TateDisk K s)) :
    (A * B).map derivative = A.map derivative * B + A * B.map derivative := by
  let τ : Matrix (Fin d) (Fin d) (TateDisk K s) →+* Matrix (Fin d) (Fin d) K⟦X⟧ :=
    (taylor (K := K) s).mapMatrix
  apply Matrix.map_injective (taylor_injective s)
  have h (U : Matrix (Fin d) (Fin d) (TateDisk K s)) :
      τ (U.map derivative) = StrictEUnit.matrixDerivative (PowerSeries.derivative K) (τ U) :=
    Matrix.ext fun i j => taylor_derivative (U i j)
  change τ ((A * B).map derivative) = τ (A.map derivative * B + A * B.map derivative)
  simp only [h, map_add, map_mul, StrictEUnit.matrixDerivative_mul]

private theorem matrix_derivative_smul (c : TateDisk K s) (A : Matrix (Fin d) (Fin d) (TateDisk K s)) :
    (c • A).map derivative = derivative c • A + c • A.map derivative := by
  apply Matrix.ext
  intro i j
  change derivative (c * A i j) = derivative c * A i j + c * derivative (A i j)
  exact derivative_mul _ _

private theorem matrix_derivative_one :
    (1 : Matrix (Fin d) (Fin d) (TateDisk K s)).map derivative = 0 := by
  have h₀ : derivative (0 : TateDisk K s) = 0 := taylor_injective s (by
    rw [taylor_derivative, map_zero, map_zero])
  have h₁ : derivative (1 : TateDisk K s) = 0 := taylor_injective s (by
    rw [taylor_derivative, map_one (taylor s), Derivation.map_one_eq_zero, map_zero])
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, h₀, h₁]

/-- Local falling connection coefficients are defined using the Euler
derivation `(t + X) d/dX`. -/
def localEulerFallingConnection (t : K) (G : Matrix (Fin d) (Fin d) (TateDisk K s)) :
    ℕ → Matrix (Fin d) (Fin d) (TateDisk K s)
  | 0 => 1
  | n + 1 =>
      let A := localEulerFallingConnection t G n
      ofPolynomial (r := s) (X + C t) • A.map derivative + A * G - (n : TateDisk K s) • A

/-- Acting on a horizontal matrix, the falling Euler connection gives the
ordinary derivative iterate multiplied by the corresponding coordinate power. -/
theorem localEulerFallingConnection_mul (t : K)
    (G V : Matrix (Fin d) (Fin d) (TateDisk K s))
    (hV : ofPolynomial (r := s) (X + C t) • V.map derivative = G * V) (n : ℕ) :
    localEulerFallingConnection t G n * V =
      ofPolynomial (r := s) (X + C t) ^ n • V.map (derivative^[n]) := by
  let x : TateDisk K s := ofPolynomial (X + C t)
  induction n with
  | zero =>
      simp [localEulerFallingConnection]
  | succ n ih =>
      let A := localEulerFallingConnection t G n
      let W := V.map (derivative^[n])
      have hStep : localEulerFallingConnection t G (n + 1) * V =
          x • (A * V).map derivative - (n : TateDisk K s) • (A * V) := by
        change (x • A.map derivative + A * G - (n : TateDisk K s) • A) * V = _
        rw [matrix_derivative_mul, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add,
          mul_assoc A G V, ← hV, Matrix.mul_smul]
      have hNext : W.map derivative = V.map (derivative^[n + 1]) := by
        ext i j
        exact (Function.iterate_succ_apply' derivative n (V i j)).symm
      have hPow : x * derivative (x ^ n) = (n : TateDisk K s) * x ^ n := by
        dsimp only [x]
        rw [derivative_localEulerCoordinate_pow]
        cases n with
        | zero => simp
        | succ k =>
            rw [Nat.succ_sub_one, pow_succ']
            ring
      rw [hStep, show A * V = x ^ n • W from ih, matrix_derivative_smul, smul_add, smul_smul,
        smul_smul, hPow, hNext, pow_succ', ← smul_smul, add_sub_cancel_left]

section GaussTranslation

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {t : E} {r : ℝ≥0} [Fact (0 < r)]

omit [CompleteSpace K] in
/-- On polynomials, translation to a Gauss point extends coefficients and
substitutes the new centered coordinate. -/
theorem translateToGaussPoint_ofPolynomial (ht : IsGaussPoint (K := K) r t) (P : K[X]) :
    translateToGaussPoint ht (ofPolynomial (r := r) P) =
      ofPolynomial (Polynomial.taylor t (P.map (algebraMap K E))) := by
  apply taylor_injective r
  rw [show taylor r (translateToGaussPoint ht (ofPolynomial P)) = polynomialTaylorAt t P from
    taylor_translateToGaussPoint_coe ht (show GaussPolynomial K r from P)]
  exact (taylor_coe r (show GaussPolynomial E r from Polynomial.taylor t (P.map (algebraMap K E)))).symm

omit [CompleteSpace K] in
/-- Evaluating a scalar at a Gauss point and restricting to a smaller disk
gives its image under the coefficient field map. -/
theorem restrict_translateToGaussPoint_algebraMap (ht : IsGaussPoint (K := K) r t) (hsr : s ≤ r) (c : K) :
    restrict hsr (translateToGaussPoint ht (algebraMap K (TateDisk K r) c)) =
      algebraMap E (TateDisk E s) (algebraMap K E c) := by
  change restrict hsr (translateToGaussPoint ht (ofPolynomial (C c))) = _
  rw [translateToGaussPoint_ofPolynomial, Polynomial.map_C, Polynomial.taylor_C]
  exact restrict_coe hsr (show GaussPolynomial E r from C (algebraMap K E c))

omit [CompleteSpace K] in
/-- The origin Euler derivation becomes the centered Euler derivation
after Gauss translation. -/
theorem translateToGaussPoint_euler (ht : IsGaussPoint (K := K) r t) (f : TateDisk K r) :
    translateToGaussPoint ht (euler f) =
      ofPolynomial (X + C t) * derivative (translateToGaussPoint ht f) := by
  change translateToGaussPoint ht (ofPolynomial X * derivative f) = _
  simp only [map_mul, translateToGaussPoint_ofPolynomial, Polynomial.map_X, Polynomial.taylor_X,
    translateToGaussPoint_derivative]

omit [CompleteSpace K] in
private theorem restrict_translateToGaussPoint_euler (ht : IsGaussPoint (K := K) r t) (hsr : s ≤ r)
    (f : TateDisk K r) :
    restrict hsr (translateToGaussPoint ht (euler f)) =
      ofPolynomial (X + C t) * derivative (restrict hsr (translateToGaussPoint ht f)) := by
  simp only [translateToGaussPoint_euler, map_mul, restrict_derivative]
  rw [show restrict hsr (ofPolynomial (X + C t)) = ofPolynomial (X + C t) from
    restrict_coe hsr (show GaussPolynomial E r from X + C t)]

omit [CompleteSpace K] in
/-- Restriction after Gauss translation carries the global falling Euler
connection to the corresponding local falling connection. -/
theorem restrict_translateToGaussPoint_eulerFallingConnection (ht : IsGaussPoint (K := K) r t)
    (hsr : s ≤ r) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) (n : ℕ) :
    let σ := (restrict (K := E) hsr).comp (translateToGaussPoint ht)
    σ.mapMatrix (eulerFallingConnection G n) = localEulerFallingConnection t (σ.mapMatrix G) n := by
  let σ := (restrict (K := E) hsr).comp (translateToGaussPoint ht)
  induction n with
  | zero => change σ.mapMatrix 1 = 1; exact map_one _
  | succ n ih =>
      let A := eulerFallingConnection G n
      have hStep : eulerFallingConnection G (n + 1) =
          A.map euler + A * G - (n : TateDisk K r) • A := Matrix.ext fun _ _ => rfl
      have hEuler : σ.mapMatrix (A.map euler) =
          ofPolynomial (r := s) (X + C t) • (σ.mapMatrix A).map derivative :=
        Matrix.ext fun i j => restrict_translateToGaussPoint_euler ht hsr (A i j)
      have hNat : σ.mapMatrix ((n : TateDisk K r) • A) = (n : TateDisk E s) • σ.mapMatrix A := by
        ext i j
        change σ ((n : TateDisk K r) * A i j) = (n : TateDisk E s) * σ (A i j)
        rw [map_mul, map_natCast]
      change σ.mapMatrix A = localEulerFallingConnection t (σ.mapMatrix G) n at ih
      change σ.mapMatrix (eulerFallingConnection G (n + 1)) =
        localEulerFallingConnection t (σ.mapMatrix G) (n + 1)
      rw [hStep, map_sub, map_add, hEuler, map_mul, hNat, ih]
      rfl

end GaussTranslation

end EValuesFactorization.TateDisk
