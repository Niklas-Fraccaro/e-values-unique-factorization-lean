import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Fin.SuccPred

/-! Weighted growth for a differential operator in a cyclic basis. -/

open scoped NNReal

namespace EValuesFactorization

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {d : ℕ}

/-- The shift part of the companion operator, before adding the last column. -/
def companionShift (v : Fin (d + 1) → F) : Fin (d + 1) → F :=
  Fin.cases 0 (fun j => v j.castSucc)

/-- In the cyclic basis, the differential operator is coefficientwise derivation
plus the shift and the last column `c`. -/
def differentialCompanion (δ : F → F) (c v : Fin (d + 1) → F) (i : Fin (d + 1)) : F :=
  (δ (v i) + companionShift v i) + v (Fin.last d) * c i

private theorem weighted_add_le (a b : F) (w : ℝ≥0) :
    ‖a + b‖₊ * w ≤ max (‖a‖₊ * w) (‖b‖₊ * w) := by
  rw [← max_mul_of_nonneg _ _ (zero_le w)]
  exact mul_le_mul_right' (IsUltrametricDist.nnnorm_add_le_max a b) w

private theorem weighted_add_eq_right {a b : F} {w : ℝ≥0}
    (h : ‖a‖₊ * w < ‖b‖₊ * w) : ‖a + b‖₊ * w = ‖b‖₊ * w := by
  have hNorm : ‖a‖₊ < ‖b‖₊ := lt_of_not_ge fun h' =>
    (not_le_of_gt h) (mul_le_mul_right' h' w)
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hNorm.ne,
    max_eq_right hNorm.le]

omit [IsUltrametricDist F] in
private theorem weighted_shift_succ (v : Fin (d + 1) → F) (s : ℝ≥0) (j : Fin d) :
    ‖companionShift v j.succ‖₊ * s ^ (j.succ : ℕ) =
      (‖v j.castSucc‖₊ * s ^ (j.castSucc : ℕ)) * s := by
  rw [companionShift, Fin.cases_succ, Fin.val_succ, pow_succ, mul_assoc]
  rfl

/-- Each iterate multiplies the weighted bound by at most the proposed
companion rate. The scalar derivative is allowed to have the same bound. -/
theorem differentialCompanion_weighted_le (δ : F → F) (c v : Fin (d + 1) → F)
    {b s C : ℝ≥0} (hbs : b ≤ s) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : ∀ i, ‖c i‖₊ * s ^ (i : ℕ) ≤ s ^ (d + 1))
    (hv : ∀ i, ‖v i‖₊ * s ^ (i : ℕ) ≤ C) (i : Fin (d + 1)) :
    ‖differentialCompanion δ c v i‖₊ * s ^ (i : ℕ) ≤ C * s := by
  have hDeriv : ‖δ (v i)‖₊ * s ^ (i : ℕ) ≤ C * s := by
    calc
      _ ≤ (b * ‖v i‖₊) * s ^ (i : ℕ) := mul_le_mul_right' (hδ _) _
      _ = (‖v i‖₊ * s ^ (i : ℕ)) * b := by ac_rfl
      _ ≤ _ := mul_le_mul' (hv i) hbs
  have hShift : ‖companionShift v i‖₊ * s ^ (i : ℕ) ≤ C * s := by
    cases i using Fin.cases with
    | zero => simp [companionShift]
    | succ j => rw [weighted_shift_succ]; exact mul_le_mul_right' (hv j.castSucc) s
  have hColumn : ‖v (Fin.last d) * c i‖₊ * s ^ (i : ℕ) ≤ C * s := by
    rw [nnnorm_mul, mul_assoc]
    calc
      _ ≤ ‖v (Fin.last d)‖₊ * s ^ (d + 1) := mul_le_mul_left' (hc i) _
      _ = (‖v (Fin.last d)‖₊ * s ^ (Fin.last d : ℕ)) * s := by rw [Fin.val_last, pow_succ, mul_assoc]
      _ ≤ _ := mul_le_mul_right' (hv _) _
  exact (weighted_add_le _ _ _).trans
    (max_le ((weighted_add_le _ _ _).trans (max_le hDeriv hShift)) hColumn)

omit [IsUltrametricDist F] in
private theorem weighted_column_eq (c v : Fin (d + 1) → F) {s C : ℝ≥0}
    {i : Fin (d + 1)} (hc : ‖c i‖₊ * s ^ (i : ℕ) = s ^ (d + 1))
    (hv : ‖v (Fin.last d)‖₊ * s ^ (Fin.last d : ℕ) = C) :
    ‖v (Fin.last d) * c i‖₊ * s ^ (i : ℕ) = C * s := by
  rw [Fin.val_last] at hv
  rw [nnnorm_mul, mul_assoc, hc, pow_succ, ← mul_assoc, hv]

/-- If the scalar derivative has strictly smaller norm than the companion
rate, a weighted maximum persists. The first coefficient attaining the rate
ensures that in the last-column case there is no cancellation. -/
theorem differentialCompanion_weighted_eq (δ : F → F) (c v : Fin (d + 1) → F)
    {b s C : ℝ≥0} (hbs : b < s) (hC : 0 < C) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : ∀ i, ‖c i‖₊ * s ^ (i : ℕ) ≤ s ^ (d + 1))
    {i₀ : Fin (d + 1)} (hcEq : ‖c i₀‖₊ * s ^ (i₀ : ℕ) = s ^ (d + 1))
    (hcLt : ∀ i < i₀, ‖c i‖₊ * s ^ (i : ℕ) < s ^ (d + 1))
    (hv : ∀ i, ‖v i‖₊ * s ^ (i : ℕ) ≤ C)
    (hvLt : ∀ i < i₀, ‖v i‖₊ * s ^ (i : ℕ) < C)
    (hvEq : ∃ i, ‖v i‖₊ * s ^ (i : ℕ) = C) :
    (∀ i < i₀, ‖differentialCompanion δ c v i‖₊ * s ^ (i : ℕ) < C * s) ∧
    ∃ i, ‖differentialCompanion δ c v i‖₊ * s ^ (i : ℕ) = C * s := by
  have hs : 0 < s := (zero_le b).trans_lt hbs
  have hDeriv (i : Fin (d + 1)) : ‖δ (v i)‖₊ * s ^ (i : ℕ) < C * s := by
    calc
      _ ≤ (b * ‖v i‖₊) * s ^ (i : ℕ) := mul_le_mul_right' (hδ _) _
      _ = (‖v i‖₊ * s ^ (i : ℕ)) * b := by ac_rfl
      _ ≤ C * b := mul_le_mul_right' (hv i) b
      _ < _ := mul_lt_mul_of_pos_left hbs hC
  have hShift (i : Fin (d + 1)) (hi : i ≤ i₀) :
      ‖companionShift v i‖₊ * s ^ (i : ℕ) < C * s := by
    cases i using Fin.cases with
    | zero => simpa [companionShift] using mul_pos hC hs
    | succ j =>
      rw [weighted_shift_succ]
      have hPred : j.castSucc < i₀ := lt_of_lt_of_le (by exact Nat.lt_succ_self j.val) hi
      exact mul_lt_mul_of_pos_right (hvLt _ hPred) hs
  have hLast (i : Fin (d + 1)) :
      ‖v (Fin.last d) * c i‖₊ * s ^ (i : ℕ) = ‖v (Fin.last d)‖₊ * (‖c i‖₊ * s ^ (i : ℕ)) := by
    rw [nnnorm_mul, mul_assoc]
  have hScale : ‖v (Fin.last d)‖₊ * s ^ (d + 1) =
      (‖v (Fin.last d)‖₊ * s ^ (Fin.last d : ℕ)) * s := by
    rw [Fin.val_last, pow_succ, mul_assoc]
  constructor
  · intro i hi
    apply (weighted_add_le _ _ _).trans_lt
    refine max_lt ((weighted_add_le _ _ _).trans_lt (max_lt (hDeriv i) (hShift i hi.le))) ?_
    rw [hLast]
    by_cases hz : v (Fin.last d) = 0
    · simpa [hz] using mul_pos hC hs
    · calc
        _ < ‖v (Fin.last d)‖₊ * s ^ (d + 1) :=
          mul_lt_mul_of_pos_left (hcLt i hi) (nnnorm_pos.mpr hz)
        _ = _ := hScale
        _ ≤ _ := mul_le_mul_right' (hv _) _
  · by_cases hTop : ‖v (Fin.last d)‖₊ * s ^ (Fin.last d : ℕ) = C
    · refine ⟨i₀, weighted_add_eq_right ?_ |>.trans (weighted_column_eq c v hcEq hTop)⟩
      rw [weighted_column_eq c v hcEq hTop]
      exact (weighted_add_le _ _ _).trans_lt (max_lt (hDeriv i₀) (hShift i₀ le_rfl))
    · obtain ⟨i, hi⟩ := hvEq
      have hiLast : i ≠ Fin.last d := fun h => hTop (h ▸ hi)
      let j : Fin d := i.castLT (by
        have hNe : (i : ℕ) ≠ d := fun h => hiLast (Fin.ext h)
        omega)
      have hji : j.castSucc = i := rfl
      have hShiftEq : ‖companionShift v j.succ‖₊ * s ^ (j.succ : ℕ) = C * s := by
        rw [weighted_shift_succ, hji, hi]
      have hColumnLt : ‖v (Fin.last d) * c j.succ‖₊ * s ^ (j.succ : ℕ) < C * s := by
        rw [hLast]
        exact ((mul_le_mul_left' (hc _) _).trans_eq hScale).trans_lt
          (mul_lt_mul_of_pos_right (lt_of_le_of_ne (hv _) hTop) hs)
      have hSumEq : ‖δ (v j.succ) + companionShift v j.succ‖₊ * s ^ (j.succ : ℕ) = C * s := by
        rw [weighted_add_eq_right (hShiftEq ▸ hDeriv j.succ), hShiftEq]
      refine ⟨j.succ, ?_⟩
      unfold differentialCompanion
      rw [add_comm, weighted_add_eq_right (hSumEq ▸ hColumnLt), hSumEq]

/-- Upper bounds for differential companion iterates, starting with any vector. -/
theorem differentialCompanion_iterate_weighted_le (δ : F → F) (c v : Fin (d + 1) → F)
    {b s C : ℝ≥0} (hbs : b ≤ s) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : ∀ i, ‖c i‖₊ * s ^ (i : ℕ) ≤ s ^ (d + 1))
    (hv : ∀ i, ‖v i‖₊ * s ^ (i : ℕ) ≤ C) (n : ℕ) (i : Fin (d + 1)) :
    ‖(differentialCompanion δ c)^[n] v i‖₊ * s ^ (i : ℕ) ≤ C * s ^ n := by
  induction n generalizing i with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hv i
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    exact differentialCompanion_weighted_le δ c _ hbs hδ hc ih i

/-- For a visible rate, at every iterate the weighted upper bound is attained
in some coordinate of the orbit of the basis vector at a minimal maximizing index. -/
theorem differentialCompanion_iterate_weighted_eq (δ : F → F) (c : Fin (d + 1) → F)
    {b s : ℝ≥0} (hbs : b < s) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : ∀ i, ‖c i‖₊ * s ^ (i : ℕ) ≤ s ^ (d + 1))
    {i₀ : Fin (d + 1)} (hcEq : ‖c i₀‖₊ * s ^ (i₀ : ℕ) = s ^ (d + 1))
    (hcLt : ∀ i < i₀, ‖c i‖₊ * s ^ (i : ℕ) < s ^ (d + 1)) (n : ℕ) :
    ∃ i, ‖(differentialCompanion δ c)^[n] (fun j => if j = i₀ then 1 else 0) i‖₊ *
      s ^ (i : ℕ) = s ^ (i₀ : ℕ) * s ^ n := by
  let e (j : Fin (d + 1)) : F := if j = i₀ then 1 else 0
  have hs : 0 < s := (zero_le b).trans_lt hbs
  have he (j : Fin (d + 1)) : ‖e j‖₊ * s ^ (j : ℕ) ≤ s ^ (i₀ : ℕ) := by
    by_cases h : j = i₀ <;> simp [e, h]
  suffices (∀ i < i₀, ‖(differentialCompanion δ c)^[n] e i‖₊ * s ^ (i : ℕ) <
        s ^ (i₀ : ℕ) * s ^ n) ∧
      ∃ i, ‖(differentialCompanion δ c)^[n] e i‖₊ * s ^ (i : ℕ) = s ^ (i₀ : ℕ) * s ^ n from this.2
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    exact ⟨fun i hi => by simpa [e, hi.ne] using pow_pos hs (i₀ : ℕ), ⟨i₀, by simp [e]⟩⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply', pow_succ s n, ← mul_assoc]
    exact differentialCompanion_weighted_eq δ c _ hbs (mul_pos (pow_pos hs _) (pow_pos hs _))
      hδ hc hcEq hcLt (differentialCompanion_iterate_weighted_le δ c e hbs.le hδ hc he n) ih.1 ih.2

end EValuesFactorization
