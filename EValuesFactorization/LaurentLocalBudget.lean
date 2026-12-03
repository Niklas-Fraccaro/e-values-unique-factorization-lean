import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! A fixed Laurent shift changes only the uniform constants of the local estimate. -/

noncomputable section

namespace EValuesFactorization

private theorem nat_log_mul_pow (p n : ℕ) (hp : 1 < p) (hn : n ≠ 0) (q : ℕ) :
    Nat.log p (n * p ^ q) = Nat.log p n + q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base hp (mul_ne_zero hn (pow_ne_zero _ (by omega))), ih]
    rfl

/-- A fixed increase of the coefficient cutoff preserves the logarithmic
allowance used to sum the good-place denominator bounds. -/
theorem shifted_local_exponent_le (p A n q d : ℕ) (hp : 1 < p) (hA : 0 < A) {e : ℝ} (he : 0 ≤ e) :
    (n + q : ℝ) * e + ((d + 1) * (1 + Nat.log p (n + q)) : ℕ) * Real.log (p : ℝ) ≤
      (q + 1 : ℝ) * (n + 1 : ℝ) * e +
        ((d + 1) * (q + 1) : ℕ) * ((1 + (Nat.log p (A * (n + 1)) : ℝ)) * Real.log (p : ℝ)) := by
  let m := A * (n + 1)
  have hm : 0 < m := Nat.mul_pos hA (Nat.succ_pos n)
  have hm' : n + 1 ≤ m := Nat.le_mul_of_pos_left _ hA
  have hq : q + 1 ≤ p ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul ih (show 2 ≤ p by omega)
      omega
  have hShift : n + q ≤ (q + 1) * (n + 1) := by
    rw [Nat.mul_add, Nat.add_mul, one_mul, mul_one]
    omega
  have hk : n + q ≤ m * p ^ q := by
    exact hShift.trans ((Nat.mul_le_mul hq hm').trans_eq (mul_comm _ _))
  have hLog : Nat.log p (n + q) ≤ Nat.log p m + q := by
    rw [← nat_log_mul_pow p m hp hm.ne' q]
    exact Nat.log_mono_right hk
  have hExpand : 1 + Nat.log p (n + q) ≤ (q + 1) * (1 + Nat.log p m) := by
    rw [Nat.mul_add, mul_one, Nat.add_mul, one_mul]
    omega
  have h1 : (n + q : ℝ) ≤ (q + 1 : ℝ) * (n + 1 : ℝ) := by exact_mod_cast hShift
  have h2 : (1 + (Nat.log p (n+q) : ℝ)) ≤ (q + 1 : ℝ) * (1 + (Nat.log p m : ℝ)) := by
    exact_mod_cast hExpand
  have hLogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  push_cast
  apply add_le_add (mul_le_mul_of_nonneg_right h1 he)
  rw [show (d + 1 : ℝ) * (q + 1) * ((1 + (Nat.log p m : ℝ)) * Real.log (p : ℝ)) =
    (d + 1 : ℝ) * ((q + 1) * (1 + (Nat.log p m : ℝ))) * Real.log (p : ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hLogp

end EValuesFactorization
