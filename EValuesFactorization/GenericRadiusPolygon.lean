import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite convergence-polygon comparison in Manjra–Remmal, Theorem 2.2.

The analytic input is a partition after the soluble cutoff, with each slope
rational of denominator bounded by the rank.
-/

namespace EValuesFactorization

/-- Every rational slope strictly below one, with denominator at most the rank,
is separated from one by the reciprocal of the rank. -/
theorem reciprocal_rank_le_one_sub_of_rationalSlope (p : ℤ) {q rank : ℕ}
    (hq : 0 < q) (hqr : q ≤ rank) (hp : (p : ℝ) / q < 1) :
    1 / (rank : ℝ) ≤ 1 - (p : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqrR : (q : ℝ) ≤ rank := by exact_mod_cast hqr
  have hpR : (p : ℝ) < q := by simpa only [one_mul] using (div_lt_iff₀ hqR).mp hp
  have hpZ : p < (q : ℤ) := by exact_mod_cast hpR
  have hGapZ : p + 1 ≤ (q : ℤ) := by omega
  have hGap : (p : ℝ) + 1 ≤ q := by exact_mod_cast hGapZ
  have hSum : (p : ℝ) / q + 1 / q ≤ 1 := by
    rw [← add_div]
    apply (div_le_iff₀ hqR).mpr
    simpa only [one_mul] using hGap
  exact (one_div_le_one_div_of_le hqR hqrR).trans (by linarith only [hSum])

/-- The accumulated log-radius defect is bounded by the lengths of the segments
times the bounds for their defect slopes. The initial vertex is on the soluble line. -/
theorem log_radius_defect_bounds_of_rationalSlopes
    (rank m : ℕ) (β : ℝ) (x y : ℕ → ℝ)
    (hSoluble : y 0 = x 0)
    (hOrdered : ∀ i < m, x i ≤ x (i + 1))
    (hSlopes : ∀ i < m, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ rank ∧
      β ≤ (p : ℝ) / q ∧ (p : ℝ) / q < 1 ∧
      y (i + 1) - y i = (p : ℝ) / q * (x (i + 1) - x i)) :
    (1 / (rank : ℝ)) * (x m - x 0) ≤ x m - y m ∧
    x m - y m ≤ (1 - β) * (x m - x 0) := by
  let c : ℝ := 1 / (rank : ℝ)
  let D (i : ℕ) := x i - y i
  have hD₀ : D 0 = 0 := sub_eq_zero.mpr hSoluble.symm
  have hStep (i : ℕ) (hi : i < m) :
      c * (x (i + 1) - x i) ≤ D (i + 1) - D i ∧
      D (i + 1) - D i ≤ (1 - β) * (x (i + 1) - x i) := by
    obtain ⟨p, q, hq, hqr, hβ, hlt, hSegment⟩ := hSlopes i hi
    have hLength : 0 ≤ x (i + 1) - x i := sub_nonneg.mpr (hOrdered i hi)
    have h₁ := mul_le_mul_of_nonneg_right
      (reciprocal_rank_le_one_sub_of_rationalSlope p hq hqr hlt) hLength
    have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hβ 1) hLength
    have hD : D (i + 1) - D i = (1 - (p : ℝ) / q) * (x (i + 1) - x i) := by
      calc
        _ = (x (i + 1) - x i) - (y (i + 1) - y i) := by dsimp [D]; ring
        _ = _ := by rw [hSegment]; ring
    rw [hD]
    exact ⟨h₁, h₂⟩
  have hTotal (i : ℕ) (hi : i ≤ m) :
      c * (x i - x 0) ≤ D i ∧ D i ≤ (1 - β) * (x i - x 0) := by
    induction i with
    | zero => simp [hD₀]
    | succ i ih =>
        have hPrior := ih (Nat.le_of_succ_le hi)
        have hLast := hStep i (Nat.lt_of_succ_le hi)
        constructor
        · calc
            _ = c * (x i - x 0) + c * (x (i + 1) - x i) := by ring
            _ ≤ D i + (D (i + 1) - D i) := add_le_add hPrior.1 hLast.1
            _ = _ := by ring
        · calc
            _ = D i + (D (i + 1) - D i) := by ring
            _ ≤ (1 - β) * (x i - x 0) + (1 - β) * (x (i + 1) - x i) :=
              add_le_add hPrior.2 hLast.2
            _ = _ := by ring
  exact hTotal m le_rfl

/-- The ordinary-to-generic comparison in logarithmic form, once the cutoff
and the rational slopes of the log generic radius have been established. -/
theorem log_ordinary_generic_radius_comparison_of_polygon
    (rank m : ℕ) (β : ℝ) {Rord Rgen ρ : ℝ}
    (hO : 0 < Rord) (hG : 0 < Rgen) (hρ : 0 < ρ)
    (x y : ℕ → ℝ) (hStart : x 0 = Real.log Rord) (hEnd : x m = Real.log ρ)
    (hSoluble : y 0 = x 0) (hGen : y m = Real.log Rgen)
    (hOrdered : ∀ i < m, x i ≤ x (i + 1))
    (hSlopes : ∀ i < m, ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ rank ∧
      β ≤ (p : ℝ) / q ∧ (p : ℝ) / q < 1 ∧
      y (i + 1) - y i = (p : ℝ) / q * (x (i + 1) - x i)) :
    (1 / (rank : ℝ)) * Real.log (ρ / Rord) ≤ Real.log (ρ / Rgen) ∧
    Real.log (ρ / Rgen) ≤ (1 - β) * Real.log (ρ / Rord) := by
  have h := log_radius_defect_bounds_of_rationalSlopes rank m β x y hSoluble hOrdered hSlopes
  rw [hStart, hEnd, hGen] at h
  rw [Real.log_div hρ.ne' hO.ne', Real.log_div hρ.ne' hG.ne']
  exact h

end EValuesFactorization
