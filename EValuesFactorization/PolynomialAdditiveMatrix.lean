import WideE.HopfMatrixExponential
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! A polynomial additive matrix family is the exponential of its nilpotent tangent. -/

noncomputable section

open StrictEUnit WideE
open scoped BigOperators Matrix Polynomial

namespace EValuesFactorization

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

omit [CharZero k] in
private theorem coeff_mul_constant_matrix (F : Matrix ι ι k[X]) (N : Matrix ι ι k) (n : ℕ) :
    Matrix.of (fun i j => ((F * (algebraMap k k[X]).mapMatrix N) i j).coeff n) =
      Matrix.of (fun i j => (F i j).coeff n) * N := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Polynomial.finset_sum_coeff, RingHom.mapMatrix_apply,
    Matrix.map_apply, Polynomial.algebraMap_apply, Polynomial.coeff_mul_C, Algebra.id.map_eq_id, RingHom.id_apply]

omit [CharZero k] in
private theorem tangent_pow_eq_factorial_smul_coeff (F : Matrix ι ι k[X]) (N : Matrix ι ι k)
    (hOne : F.map (Polynomial.aeval (0 : k)) = 1)
    (hD : matrixDerivative (Polynomial.derivative' (R := k)) F =
      F * (algebraMap k k[X]).mapMatrix N) (n : ℕ) :
    N ^ n = (n.factorial : k) • (fun i j => (F i j).coeff n : Matrix ι ι k) := by
  let B (m : ℕ) : Matrix ι ι k := fun i j => (F i j).coeff m
  have hRec (m : ℕ) : ((m : k) + 1) • B (m + 1) = B m * N := by
    change ((m : k) + 1) • B (m + 1) = Matrix.of (fun i j => (F i j).coeff m) * N
    rw [← coeff_mul_constant_matrix F N m]
    apply Matrix.ext
    intro i j
    have h := congrArg (fun A : Matrix ι ι k[X] => (A i j).coeff m) hD
    change (F i j).derivative.coeff m = _ at h
    rw [Polynomial.coeff_derivative, mul_comm] at h
    exact h
  induction n with
  | zero =>
    change N ^ 0 = ((Nat.factorial 0 : ℕ) : k) • B 0
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul]
    calc
      1 = F.map (Polynomial.aeval (0 : k)) := hOne.symm
      _ = B 0 := Matrix.ext fun i j => (Polynomial.coeff_zero_eq_aeval_zero (F i j)).symm
  | succ n ih =>
    change N ^ (n + 1) = (Nat.factorial (n + 1) : k) • B (n + 1)
    rw [pow_succ, ih, Matrix.smul_mul, ← hRec n, smul_smul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, mul_comm (n.factorial : k)]

omit [CharZero k] in
/-- A polynomial fundamental matrix for a constant connection, normalized
at zero, forces that connection matrix to be nilpotent. -/
theorem isNilpotent_matrix_of_polynomialDifferentialEquation (F : Matrix ι ι k[X]) (N : Matrix ι ι k)
    (hOne : F.map (Polynomial.aeval (0 : k)) = 1)
    (hD : matrixDerivative (Polynomial.derivative' (R := k)) F =
      F * (algebraMap k k[X]).mapMatrix N) :
    IsNilpotent N := by
  have hCoeffs := tangent_pow_eq_factorial_smul_coeff F N hOne hD
  let m := (Finset.univ : Finset (ι × ι)).sup (fun ij => (F ij.1 ij.2).natDegree) + 1
  refine ⟨m, ?_⟩
  rw [hCoeffs m]
  apply Matrix.ext
  intro i j
  have hDeg : (F i j).natDegree ≤
      (Finset.univ : Finset (ι × ι)).sup (fun ij => (F ij.1 ij.2).natDegree) :=
    Finset.le_sup (f := fun ij : ι × ι => (F ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  rw [Matrix.smul_apply, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hDeg), smul_zero]
  rfl

set_option maxHeartbeats 1300000 in
/-- The literal matrix of a regular additive family is the finite
exponential of its derivative at zero, and this derivative is nilpotent. -/
theorem polynomial_additive_matrix_eq_exponential [Infinite k] (F : Matrix ι ι k[X])
    (hOne : F.map (Polynomial.aeval (0 : k)) = 1)
    (hMul : ∀ t u : k, F.map (Polynomial.aeval (t + u)) =
      F.map (Polynomial.aeval t) * F.map (Polynomial.aeval u)) :
    let N : Matrix ι ι k := fun i j => (F i j).derivative.eval 0
    IsNilpotent N ∧ F = polynomialMatrixExponential N := by
  let N : Matrix ι ι k := fun i j => (F i j).derivative.eval 0
  have hD : matrixDerivative (Polynomial.derivative' (R := k)) F =
      F * (algebraMap k k[X]).mapMatrix N := by
    apply Matrix.ext
    intro i j
    apply Polynomial.funext
    intro t
    have hComp : (F i j).comp (Polynomial.X + Polynomial.C t) =
        ∑ l, Polynomial.C ((F i l).eval t) * F l j := by
      apply Polynomial.funext
      intro u
      have h := congrArg (fun A : Matrix ι ι k => A i j) (hMul t u)
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_finset_sum, Polynomial.eval_mul]
      rw [add_comm u t]
      exact h
    have h := congrArg (fun p : k[X] => p.derivative.eval 0) hComp
    simp only [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, Polynomial.eval_mul, Polynomial.eval_one, mul_one,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
      Polynomial.derivative_sum, Polynomial.derivative_mul, zero_mul] at h
    change (F i j).derivative.eval t = ((F * (algebraMap k k[X]).mapMatrix N) i j).eval t
    simp only [Matrix.mul_apply, Polynomial.eval_finset_sum, Polynomial.eval_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, Polynomial.algebraMap_apply, Polynomial.eval_C, Algebra.id.map_eq_id, RingHom.id_apply]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, one_mul] at h
    exact h
  have hCoeffs := tangent_pow_eq_factorial_smul_coeff F N hOne hD
  have hN := isNilpotent_matrix_of_polynomialDifferentialEquation F N hOne hD
  refine ⟨hN, ?_⟩
  let E := polynomialMatrixExponential N
  have hE₀ : E.map (Polynomial.aeval (0 : k)) = 1 := by
    rw [polynomialMatrixExponential_eval N hN, zero_smul, IsNilpotent.exp_zero]
  have hECoeffs := tangent_pow_eq_factorial_smul_coeff E N hE₀ (polynomialMatrixExponential_derivative N hN)
  apply Matrix.ext
  intro i j
  apply Polynomial.ext
  intro n
  have h := congrArg (fun A : Matrix ι ι k => A i j) ((hCoeffs n).symm.trans (hECoeffs n))
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h

end EValuesFactorization
