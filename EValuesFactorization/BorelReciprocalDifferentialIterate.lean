import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Integral binomial transport of divided differential iterates under reciprocation. -/

noncomputable section

open scoped BigOperators

namespace EValuesFactorization

variable {k K M : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup M] [Module K M]

private theorem reciprocal_iterate_choose (n j : ℕ) :
    ((n + j + 3 : ℕ) : K) * (n.choose (j + 1) : K) +
      ((j + 2 : ℕ) : K) * (n.choose j : K) =
      ((n + 2 : ℕ) : K) * ((n + 1).choose (j + 1) : K) := by
  have hPascal : ((n + 1).choose (j + 1) : K) = (n.choose j : K) + (n.choose (j + 1) : K) := by
    exact_mod_cast Nat.choose_succ_succ n j
  have hWeighted : ((n + 1 : ℕ) : K) * (n.choose j : K) =
      ((n + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) := by
    exact_mod_cast Nat.succ_mul_choose_eq n j
  rw [hPascal] at hWeighted ⊢
  push_cast at hWeighted ⊢
  linear_combination -hWeighted

private theorem reciprocal_iterate_smul_sum (x : K) (V : ℕ → M) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (((n + j + 2 : ℕ) : K) * (n.choose j : K) *
        x ^ (n + j + 3)) • V (j + 1)) +
      (∑ j ∈ Finset.range (n + 1), (((j + 2 : ℕ) : K) * (n.choose j : K) *
        x ^ (n + j + 4)) • V (j + 2)) =
      ((n + 2 : ℕ) : K) • ∑ j ∈ Finset.range (n + 2),
        ((n + 1).choose j : K) • (x ^ (n + j + 3) • V (j + 1)) := by
  let L (j : ℕ) := (((n + j + 2 : ℕ) : K) * (n.choose j : K) * x ^ (n + j + 3)) • V (j + 1)
  let R (j : ℕ) := if j = 0 then 0 else
    (((j + 1 : ℕ) : K) * (n.choose (j - 1) : K) * x ^ (n + j + 3)) • V (j + 1)
  have hL : (∑ j ∈ Finset.range (n + 1), L j) = ∑ j ∈ Finset.range (n + 2), L j := by
    rw [Finset.sum_range_succ L (n + 1)]
    simp [L, Nat.choose_succ_self]
  have hR : (∑ j ∈ Finset.range (n + 1), (((j + 2 : ℕ) : K) * (n.choose j : K) *
        x ^ (n + j + 4)) • V (j + 2)) = ∑ j ∈ Finset.range (n + 2), R j := by
    rw [Finset.sum_range_succ' R (n + 1)]
    simp only [R, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [show n + (j + 1) + 3 = n + j + 4 by omega]
  change (∑ j ∈ Finset.range (n + 1), L j) + _ = _
  rw [hL, hR, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero => simp [L, R, smul_smul]
  | succ j =>
    simp only [L, R, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, smul_smul, ← add_smul]
    change (((((n + j + 3 : ℕ) : K) * (n.choose (j + 1) : K) * x ^ (n + j + 4)) +
      (((j + 2 : ℕ) : K) * (n.choose j : K) * x ^ (n + j + 4))) • V (j + 2)) = _
    rw [← add_mul, reciprocal_iterate_choose, mul_assoc]
    rfl

set_option maxHeartbeats 1300000 in
/-- At divided order `n+1`, the reciprocal derivative uses only the first
`n+1` original divided iterates, with integral binomial multipliers. -/
theorem dividedDifferentialIterate_reciprocal (d : Derivation k K K) (x : K) (hx : d x = 1)
    (D : M →+ M) (hD : ∀ a f, D (a • f) = d a • f + a • D f)
    (V W : ℕ → M) (h0 : W 0 = V 0)
    (hV : ∀ n, D (V n) = ((n + 1 : ℕ) : K) • V (n + 1))
    (hW : ∀ n, (-x ^ 2) • D (W n) = ((n + 1 : ℕ) : K) • W (n + 1)) (n : ℕ) :
    W (n + 1) = ((-1 : K) ^ (n + 1)) • ∑ j ∈ Finset.range (n + 1),
      (n.choose j : K) • (x ^ (n + j + 2) • V (j + 1)) := by
  have hNat (j : ℕ) : d (j : K) = 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, map_add, ih, d.map_one_eq_zero, zero_add]
  have hSign (j : ℕ) : d ((-1 : K) ^ j) = 0 := by
    rw [d.leibniz_pow, map_neg, d.map_one_eq_zero, neg_zero, smul_zero, nsmul_zero]
  have hPow (j : ℕ) : d (x ^ j) = (j : K) * x ^ (j - 1) := by
    rw [d.leibniz_pow, hx, smul_eq_mul, mul_one, nsmul_eq_mul]
  have cancel (t : ℕ) (ht : t ≠ 0) : Function.Injective (fun f : M => (t : K) • f) :=
    smul_right_injective M (Nat.cast_ne_zero.mpr ht)
  induction n with
  | zero =>
    simpa [h0, hV, neg_smul] using (hW 0).symm
  | succ n ih =>
    apply cancel (n + 2) (by omega)
    change ((n + 1 + 1 : ℕ) : K) • W (n + 1 + 1) = ((n + 1 + 1 : ℕ) : K) • _
    rw [← hW (n + 1), ih, hD, hSign, zero_smul, zero_add, smul_smul, smul_smul]
    have hFactor : (-x ^ 2) * (-1 : K) ^ (n + 1) = (-1 : K) ^ (n + 2) * x ^ 2 := by
      rw [pow_succ (-1 : K) (n + 1)]
      ring
    rw [hFactor, ← smul_smul ((-1 : K) ^ (n + 2)) (x ^ 2),
      mul_comm (((n + 1 + 1 : ℕ) : K)) ((-1 : K) ^ (n + 1 + 1)), ← smul_smul]
    apply congrArg (fun f : M => ((-1 : K) ^ (n + 2)) • f)
    rw [map_sum, Finset.smul_sum]
    trans (∑ j ∈ Finset.range (n + 1), (((n + j + 2 : ℕ) : K) * (n.choose j : K) *
        x ^ (n + j + 3)) • V (j + 1)) +
      (∑ j ∈ Finset.range (n + 1), (((j + 2 : ℕ) : K) * (n.choose j : K) *
        x ^ (n + j + 4)) • V (j + 2))
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hD, hNat, zero_smul, zero_add, hD, hPow, hV]
      simp only [smul_add, smul_smul, show n + j + 2 - 1 = n + j + 1 by omega]
      congr 1 <;> congr 1 <;> simp only [pow_add] <;> ring
    · simpa only [show ∀ j, n + 1 + j + 2 = n + j + 3 by omega] using
        reciprocal_iterate_smul_sum x V n

end EValuesFactorization
