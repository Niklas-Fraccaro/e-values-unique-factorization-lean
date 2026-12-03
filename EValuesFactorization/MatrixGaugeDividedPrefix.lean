import MatrixDiagonalGaugeDivided
import FundamentalMatrixConstants

/-! Literal divided connection prefixes under a finite matrix gauge. -/

noncomputable section

open StrictEUnit
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) K

/-- Inverting the same derivative-jet gauge reverses its differential
intertwining relation. -/
theorem matrixGauge_inverse_equation (d : Derivation k K K) (A B P Q : M)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h : matrixDerivative d Q + Q * B = A * Q) : matrixDerivative d P + P * A = B * P := by
  have hh : (matrixDerivative d P + P * A) * Q = B := by
    rw [add_mul, mul_assoc P A Q, ← h, mul_add, ← add_assoc, ← matrixDerivative_mul, hPQ,
      matrixDerivative_one, zero_add, ← mul_assoc, hPQ, one_mul]
  have hh' := congrArg (fun X : M => X * P) hh
  change ((matrixDerivative d P + P * A) * Q) * P = B * P at hh'
  rwa [mul_assoc, hQP, mul_one] at hh'

private theorem rowConnection_rightGauge (d : Derivation k K K) (A B P : M)
    (hGauge : matrixDerivative d P + P * A = B * P) (v : Fin r → K) :
    matrixRowConnection d A (v ᵥ* P) = matrixRowConnection d B v ᵥ* P := by
  have hDeriv : (fun j => d ((v ᵥ* P) j)) =
      (fun j => d (v j)) ᵥ* P + v ᵥ* matrixDerivative d P := by
    funext j
    simp only [Matrix.vecMul, dotProduct, map_sum, Pi.add_apply, matrixDerivative_apply,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hRow (C : M) (u : Fin r → K) : matrixRowConnection d C u = (fun j => d (u j)) + u ᵥ* C := rfl
  rw [hRow, hRow, hDeriv, Matrix.add_vecMul, Matrix.vecMul_vecMul, add_assoc, ← Matrix.vecMul_add, hGauge,
    Matrix.vecMul_vecMul]

private theorem rowConnection_iterate_rightGauge (d : Derivation k K K) (A B P : M)
    (hGauge : matrixDerivative d P + P * A = B * P) (v : Fin r → K) (n : ℕ) :
    (matrixRowConnection d A : (Fin r → K) → (Fin r → K))^[n] (v ᵥ* P) =
      ((matrixRowConnection d B : (Fin r → K) → (Fin r → K))^[n] v) ᵥ* P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rowConnection_rightGauge d A B P hGauge]

set_option maxHeartbeats 1300000 in
private theorem matrixConnectionSequence_mul_gauge (d : Derivation k K K) (A B P : M)
    (hGauge : matrixDerivative d P + P * A = B * P) (n : ℕ) (i j : Fin r) :
    (matrixConnectionSequence d B n * P) i j = ∑ ab ∈ Finset.antidiagonal n,
      (n.choose ab.1 : K) * ∑ l : Fin r, ((d : K → K)^[ab.1] (P i l)) *
        matrixConnectionSequence d A ab.2 l j := by
  classical
  let unit (i : Fin r) (j : Fin r) := (1 : M) i j
  have hVec : unit i ᵥ* P = fun j => P i j := by
    funext j
    change ((1 : M) * P) i j = P i j
    rw [one_mul]
  have hRows : (fun j => P i j) = ∑ l : Fin r, fun j => P i l * unit l j := by
    funext j
    simp [unit, Matrix.one_apply]
  have h := rowConnection_iterate_rightGauge d A B P hGauge (unit i) n
  rw [hVec, hRows, matrixRowConnection_iterate_unit] at h
  have hSum : (matrixRowConnection d A : (Fin r → K) → (Fin r → K))^[n]
      (∑ l : Fin r, fun j => P i l * unit l j) =
      ∑ l : Fin r, (matrixRowConnection d A : (Fin r → K) → (Fin r → K))^[n] (fun j => P i l * unit l j) := by
    simpa only [Module.End.pow_apply] using (map_sum (matrixRowConnection d A ^ n)
      (fun l : Fin r => fun j => P i l * unit l j) Finset.univ)
  rw [hSum] at h
  simp_rw [matrixRowConnection_iterate_mul, unit, matrixRowConnection_iterate_unit] at h
  have hj := congrFun h j
  rw [Finset.sum_comm] at hj
  change _ = (matrixConnectionSequence d B n * P) i j at hj
  rw [← hj]
  simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1300000 in
/-- The literal divided prefix of the gauged system, before the final
right inverse gauge. The two derivative orders add to the exact prefix order. -/
theorem dividedMatrixConnectionSequence_mul_gauge [CharZero K]
    (d : Derivation k K K) (A B P : M) (hGauge : matrixDerivative d P + P * A = B * P)
    (n : ℕ) (i j : Fin r) :
    (n.factorial : K)⁻¹ * (matrixConnectionSequence d B n * P) i j = ∑ ab ∈ Finset.antidiagonal n,
      ∑ l : Fin r, ((ab.1.factorial : K)⁻¹ * (d : K → K)^[ab.1] (P i l)) *
        ((ab.2.factorial : K)⁻¹ * matrixConnectionSequence d A ab.2 l j) := by
  rw [matrixConnectionSequence_mul_gauge d A B P hGauge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hab
  have heq : a + b = n := Finset.mem_antidiagonal.mp hab
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hFactor : (n.factorial : K)⁻¹ * (n.choose a : K) = (a.factorial : K)⁻¹ * (b.factorial : K)⁻¹ := by
    rw [← heq, Nat.cast_add_choose K]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b))]
  rw [hFactor]
  ring

end EValuesFactorization
