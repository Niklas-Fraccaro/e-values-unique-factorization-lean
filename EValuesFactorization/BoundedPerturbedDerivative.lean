import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Group.Hom.End

/-! A commuting power-bounded residue preserves boundedness of a contractive derivative. -/

namespace EValuesFactorization

variable {M : Type*} [SeminormedAddCommGroup M] [IsUltrametricDist M]

/-- Subtracting a commuting power-bounded endomorphism from a contractive
endomorphism gives another power-bounded operator. -/
theorem norm_iterate_sub_le_of_commute (δ P : M →+ M) (hComm : Function.Commute δ P)
    (hδ : ∀ x, ‖δ x‖ ≤ ‖x‖) {B : ℝ}
    (hP : ∀ k x, ‖(P : M → M)^[k] x‖ ≤ B * ‖x‖) (n : ℕ) (x : M) :
    ‖(⇑(δ - P) : M → M)^[n] x‖ ≤ B * ‖x‖ := by
  have hAll (m k : ℕ) : ‖(P : M → M)^[k] ((⇑(δ - P) : M → M)^[m] x)‖ ≤ B * ‖x‖ := by
    induction m generalizing k with
    | zero => exact hP k x
    | succ m ih =>
      let z := (⇑(δ - P) : M → M)^[m] x
      rw [Function.iterate_succ_apply']
      change ‖(P : M → M)^[k] (δ z - P z)‖ ≤ _
      have hMul : (P : M → M)^[k] (δ z - P z) =
          δ ((P : M → M)^[k] z) - (P : M → M)^[k + 1] z := by
        have hSub (j : ℕ) (a b : M) :
            (P : M → M)^[j] (a - b) = (P : M → M)^[j] a - (P : M → M)^[j] b := by
          induction j with
          | zero => rfl
          | succ j ih =>
            simp only [Function.iterate_succ_apply', ih, map_sub]
        rw [hSub, (hComm.iterate_right k).eq, Function.iterate_succ_apply]
      rw [hMul]
      exact (by simpa only [sub_eq_add_neg, norm_neg] using
        IsUltrametricDist.norm_add_le_max (δ ((P : M → M)^[k] z)) (-((P : M → M)^[k + 1] z)) :
        ‖δ ((P : M → M)^[k] z) - (P : M → M)^[k + 1] z‖ ≤
          max ‖δ ((P : M → M)^[k] z)‖ ‖(P : M → M)^[k + 1] z‖).trans
          (max_le ((hδ _).trans (ih k)) (ih (k + 1)))
  exact hAll n 0

/-- A nilpotent commuting residue with operator bound `C` costs at most
`C ^ (d - 1)` when added to a contractive derivative. -/
theorem norm_iterate_sub_le_of_nilpotent (δ P : M →+ M) (hComm : Function.Commute δ P)
    (hδ : ∀ x, ‖δ x‖ ≤ ‖x‖) {C : ℝ} (hC : 1 ≤ C) (hP : ∀ x, ‖P x‖ ≤ C * ‖x‖)
    {d : ℕ} (hNil : ∀ x, (P : M → M)^[d] x = 0) (n : ℕ) (x : M) :
    ‖(⇑(δ - P) : M → M)^[n] x‖ ≤ C ^ (d - 1) * ‖x‖ := by
  apply norm_iterate_sub_le_of_commute δ P hComm hδ _ n x
  intro k y
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  by_cases hk : k < d
  · have hIter (j : ℕ) : ‖(P : M → M)^[j] y‖ ≤ C ^ j * ‖y‖ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (hP _).trans (mul_le_mul_of_nonneg_left ih hC₀)
    exact (hIter k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC (Nat.le_sub_one_of_lt hk)) (norm_nonneg y))
  · have he : k = d + (k - d) := (Nat.add_sub_of_le (Nat.le_of_not_gt hk)).symm
    rw [he, Function.iterate_add_apply, hNil, norm_zero]
    exact mul_nonneg (pow_nonneg hC₀ _) (norm_nonneg _)

end EValuesFactorization
