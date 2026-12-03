import WideE.AdjointExponential

/-! Integral diagonal matrices scale root directions and reflect their weights. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

/-- The diagonal matrix with the given integral exponents. -/
def integralWeightDiagonal (w : ι → ℤ) (t : kˣ) : Mat :=
  Matrix.diagonal fun i => (↑(t ^ (w i)) : k)

theorem integralWeightDiagonal_mul (w : ι → ℤ) (r s : kˣ) :
    integralWeightDiagonal w (r * s) = integralWeightDiagonal w r * integralWeightDiagonal w s := by
  rw [integralWeightDiagonal, integralWeightDiagonal, integralWeightDiagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  exact congrArg Units.val (mul_zpow r s (w i))

@[simp] theorem integralWeightDiagonal_one (w : ι → ℤ) :
    integralWeightDiagonal w (1 : kˣ) = 1 := by
  simp [integralWeightDiagonal, Matrix.diagonal_one]

private theorem exp_intertwines {C X Y : Mat} (h : C * X = Y * C)
    (hX : IsNilpotent X) (hY : IsNilpotent Y) : C * exp X = exp Y * C := by
  have hPow (n : ℕ) : C * X ^ n = Y ^ n * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  have hX' : X ^ (m + n) = 0 := pow_eq_zero_of_le (by omega) hm
  have hY' : Y ^ (m + n) = 0 := pow_eq_zero_of_le (by omega) hn
  rw [IsNilpotent.exp_eq_sum hX', IsNilpotent.exp_eq_sum hY', Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, smul_mul_assoc, hPow]

/-- In a diagonal weight basis, a nonzero entry of a weight vector has the corresponding weight difference. -/
theorem weightDifference_of_diagonalBracket_entry_ne_zero (w : ι → ℤ) (X : Mat) (n : ℤ)
    (h : ⁅Matrix.diagonal (fun i => (w i : k)), X⁆ = (n : k) • X)
    (i j : ι) (hx : X i j ≠ 0) : w i - w j = n := by
  have he := congrArg (fun M : Mat => M i j) h
  change (Matrix.diagonal (fun i => (w i : k)) * X - X * Matrix.diagonal (fun i => (w i : k))) i j =
    ((n : k) • X) i j at he
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, mul_comm (X i j), ← sub_mul, ← Int.cast_sub] at he
  exact Int.cast_injective ((mul_eq_mul_right_iff.mp he).resolve_right hx)

set_option maxHeartbeats 600000 in
/-- A weight-n matrix is scaled by the n-th power under the diagonal action. -/
theorem integralWeightDiagonal_mul_exp_of_lie (w : ι → ℤ) (t : kˣ) (X : Mat) (n : ℤ)
    (hX : IsNilpotent X)
    (h : ⁅Matrix.diagonal (fun i => (w i : k)), X⁆ = (n : k) • X) :
    integralWeightDiagonal w t * exp X = exp ((↑(t ^ n) : k) • X) * integralWeightDiagonal w t := by
  apply exp_intertwines _ hX (hX.smul _)
  apply Matrix.ext
  intro i j
  simp only [integralWeightDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : X i j = 0
  · simp [hx]
  have hw := weightDifference_of_diagonalBracket_entry_ne_zero w X n h i j hx
  rw [show w i = n + w j by omega, zpow_add]
  simp only [Units.val_mul]
  ring

set_option maxHeartbeats 600000 in
/-- A matrix that flips the integral Cartan weights also flips the corresponding diagonal torus. -/
theorem mul_integralWeightDiagonal_of_cartan_flip (w : ι → ℤ) (W : Mat) (t : kˣ)
    (h : W * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W) :
    W * integralWeightDiagonal w t = integralWeightDiagonal w t⁻¹ * W := by
  apply Matrix.ext
  intro i j
  simp only [integralWeightDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : W i j = 0
  · simp [hx]
  have he := congrArg (fun M : Mat => M i j) h
  change (W * Matrix.diagonal (fun i => (w i : k))) i j =
    (-Matrix.diagonal (fun i => (w i : k)) * W) i j at he
  rw [Matrix.mul_diagonal, neg_mul, Matrix.neg_apply, Matrix.diagonal_mul] at he
  have hw : (w j : k) = -(w i : k) := mul_left_cancel₀ hx (by
    calc
      W i j * (w j : k) = -((w i : k) * W i j) := he
      _ = W i j * -(w i : k) := by ring)
  have hw' : w j = -w i := Int.cast_injective (by simpa using hw)
  rw [hw', zpow_neg, inv_zpow, mul_comm]

end

end EValuesFactorization
