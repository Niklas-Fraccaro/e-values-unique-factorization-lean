import Mathlib.RingTheory.Polynomial.Pochhammer
import IndicialBinomialRootTransfer

/-! The inverse Fourier transform of the indicial face at a finite Borel point. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

private theorem falling_add_eval (l j : ℕ) (x : K) :
    (descPochhammer K (l + j)).eval x =
      (descPochhammer K l).eval x * (descPochhammer K j).eval (x - (l : K)) := by
  have h := congrArg (eval x) (descPochhammer_mul (R := K) l j)
  simpa only [eval_mul, eval_comp, eval_sub, eval_X, eval_natCast] using h.symm

private theorem falling_reflect_eval (j : ℕ) (x : K) :
    (descPochhammer K j).eval (x + (j : K)) = (-1 : K) ^ j * (descPochhammer K j).eval (-x - 1) := by
  rw [descPochhammer_eval_eq_ascPochhammer, add_sub_cancel_right]
  rw [← show -(-x - 1) = x + 1 by ring]
  exact ascPochhammer_eval_neg_eq_descPochhammer K (-x - 1 : K) j

/-- The source indicial polynomial in the falling basis for the original
ordinary derivatives. -/
def borelLocalIndicial (r : ℕ) (c : Fin (r + 1) → K) : K[X] :=
  ∑ j : Fin (r + 1), C (c j) * descPochhammer K j.val

/-- The leading symbol at infinity after removing the exponential phase.
The source term `(x-a)^l ∂^j` contributes `(-1)^j (ν+j)_l` in the
inverse Fourier convention `x-a ↦ ∂-a`, `∂ ↦ -z`. -/
def inverseFourierPhaseIndicial (r m : ℕ) (c : Fin (r + 1) → K) : K[X] :=
  ∑ j : Fin (r + 1), if r ≤ m + j.val then
    C ((-1 : K) ^ j.val * c j) *
      (descPochhammer K (m + j.val - r)).comp (X + C (j.val : K))
    else 0

private theorem shiftedFalling_natDegree (n : ℕ) (a : K) :
    ((descPochhammer K n).comp (X + C a)).natDegree = n := by
  rw [Polynomial.natDegree_comp, descPochhammer_natDegree, natDegree_X_add_C, mul_one]

set_option maxHeartbeats 850000 in
/-- The phase indicial polynomial has degree equal to the multiplicity
of the finite root of the leading source coefficient. -/
theorem inverseFourierPhaseIndicial_natDegree (r m : ℕ) (c : Fin (r + 1) → K)
    (hc : c (Fin.last r) ≠ 0) : (inverseFourierPhaseIndicial r m c).natDegree = m := by
  classical
  let term (j : Fin (r + 1)) : K[X] := if r ≤ m + j.val then
    C ((-1 : K) ^ j.val * c j) *
      (descPochhammer K (m + j.val - r)).comp (X + C (j.val : K))
    else 0
  have hDegree (j : Fin (r + 1)) (h : r ≤ m + j.val) : (term j).natDegree ≤ m + j.val - r := by
    dsimp only [term]
    rw [if_pos h]
    exact (natDegree_C_mul_le _ _).trans_eq (shiftedFalling_natDegree _ _)
  change (∑ j, term j).natDegree = m
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro j _
    by_cases hj : r ≤ m + j.val
    · exact (hDegree j hj).trans (by have := j.isLt; omega)
    · simp [term, hj]
  · apply le_natDegree_of_ne_zero
    rw [finset_sum_coeff, Finset.sum_eq_single (Fin.last r)]
    · have hLast : r ≤ m + r := by omega
      simp only [term, Fin.val_last, if_pos hLast, Nat.add_sub_cancel, coeff_C_mul]
      have hMonic : ((descPochhammer K m).comp (X + C (r : K))).Monic :=
        (monic_descPochhammer K m).comp_X_add_C _
      have hCoeff : ((descPochhammer K m).comp (X + C (r : K))).coeff m = 1 := by
        have h := coeff_natDegree (p := (descPochhammer K m).comp (X + C (r : K)))
        rwa [shiftedFalling_natDegree, hMonic.leadingCoeff] at h
      rw [hCoeff, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
    · intro j _ hj
      by_cases h : r ≤ m + j.val
      · apply coeff_eq_zero_of_natDegree_lt
        have hNotLast : j.val ≠ r := fun hv => hj (Fin.ext hv)
        have hlt : j.val < r := by have := j.isLt; omega
        exact (hDegree j h).trans_lt (by omega)
      · simp [term, h]
    · simp

set_option maxHeartbeats 850000 in
/-- When the leading zero has multiplicity at least the Borel order,
the new symbol has the reflected source roots and a falling factor. -/
theorem inverseFourierPhaseIndicial_eval_of_order_le {r m : ℕ} (h : r ≤ m)
    (c : Fin (r + 1) → K) (x : K) :
    (inverseFourierPhaseIndicial r m c).eval x =
      (borelLocalIndicial r c).eval (-x - 1) * (descPochhammer K (m - r)).eval x := by
  unfold inverseFourierPhaseIndicial borelLocalIndicial
  rw [eval_finset_sum, eval_finset_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hj : r ≤ m + j.val := h.trans (Nat.le_add_right _ _)
  simp only [if_pos hj, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  rw [show m + j.val - r = j.val + (m - r) by omega, falling_add_eval, add_sub_cancel_right,
    falling_reflect_eval]
  have hs : (-1 : K) ^ j.val * (-1 : K) ^ j.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = ((-1 : K) ^ j.val * (-1 : K) ^ j.val) *
        (c j * (descPochhammer K j.val).eval (-x - 1) * (descPochhammer K (m - r)).eval x) := by ring
    _ = _ := by rw [hs, one_mul]

set_option maxHeartbeats 850000 in
/-- When the leading zero has smaller multiplicity, the reflected source
symbol has the new symbol as a factor, with the expected missing falling terms. -/
theorem borelLocalIndicial_eval_of_multiplicity_le {r m : ℕ} (h : m ≤ r)
    (c : Fin (r + 1) → K) (hc : ∀ j, m + j.val < r → c j = 0) (x : K) :
    (borelLocalIndicial r c).eval (-x - 1) =
      ((-1 : K) ^ (r - m) * (descPochhammer K (r - m)).eval (-x - 1)) *
        (inverseFourierPhaseIndicial r m c).eval x := by
  unfold inverseFourierPhaseIndicial borelLocalIndicial
  rw [eval_finset_sum, eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : r ≤ m + j.val
  · let d := r - m
    let b := j.val - d
    have hdb : d + b = j.val := by dsimp [d, b]; omega
    have hm : m + j.val - r = b := by dsimp [d, b]; omega
    have hshift : (j.val : K) = (d : K) + (b : K) := by rw [← Nat.cast_add, hdb]
    have hEvalArgument : x + (j.val : K) = (x + (d : K)) + (b : K) := by rw [hshift, add_assoc]
    have hNegArgument : -(x + (d : K)) - 1 = -x - 1 - (d : K) := by ring
    simp only [if_pos hj, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [hm, hEvalArgument, falling_reflect_eval, hNegArgument]
    have hSource : (descPochhammer K j.val).eval (-x - 1) =
        (descPochhammer K d).eval (-x - 1) * (descPochhammer K b).eval (-x - 1 - (d : K)) := by
      rw [← hdb, falling_add_eval]
    have hSign : (-1 : K) ^ d * (-1 : K) ^ j.val * (-1 : K) ^ b = 1 := by
      calc
        _ = (-1 : K) ^ j.val * ((-1 : K) ^ d * (-1 : K) ^ b) := by ring
        _ = 1 := by rw [← pow_add, hdb, ← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [hSource]
    calc
      _ = ((-1 : K) ^ d * (-1 : K) ^ j.val * (-1 : K) ^ b) *
          (c j * ((descPochhammer K d).eval (-x - 1) *
            (descPochhammer K b).eval (-x - 1 - (d : K)))) := by rw [hSign, one_mul]
      _ = _ := by ring
  · rw [if_neg hj, hc j (lt_of_not_ge hj)]
    simp

/-- Rationality of the source exponents implies rationality of the
indicial roots in the inverse Fourier phase at that same point. -/
theorem inverseFourierPhaseIndicial_rational_roots [CharZero K] {r m : ℕ} (c : Fin (r + 1) → K)
    (hc : ∀ j, m + j.val < r → c j = 0)
    (hRat : ∀ y, (borelLocalIndicial r c).eval y = 0 → ∃ q : ℚ, (q : K) = y)
    (x : K) (hx : (inverseFourierPhaseIndicial r m c).eval x = 0) : ∃ q : ℚ, (q : K) = x := by
  have hReflect : (borelLocalIndicial r c).eval (-x - 1) = 0 → ∃ q : ℚ, (q : K) = x := by
    intro hSource
    obtain ⟨q, hq⟩ := hRat _ hSource
    refine ⟨-q - 1, ?_⟩
    push_cast
    rw [hq]
    ring
  by_cases hr : r ≤ m
  · rw [inverseFourierPhaseIndicial_eval_of_order_le hr] at hx
    rcases mul_eq_zero.mp hx with hSource | hFalling
    · exact hReflect hSource
    · obtain ⟨j, _, hj⟩ := (StrictEUnit.descPochhammer_eval_eq_zero_iff_natCast (m - r) x).mp hFalling
      exact ⟨j, by exact_mod_cast hj.symm⟩
  · apply hReflect
    rw [borelLocalIndicial_eval_of_multiplicity_le (le_of_not_ge hr) c hc, hx, mul_zero]

end EValuesFactorization
