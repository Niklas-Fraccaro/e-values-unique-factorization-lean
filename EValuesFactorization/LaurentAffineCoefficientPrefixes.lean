import EValuesFactorization.RationalLaurentProductDenominators

/-! Affine coefficient extraction preserves prefix estimates at a linear cutoff. -/

noncomputable section

open HahnSeries
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Every sampled coefficient either vanishes below the Laurent support
or occurs in the shifted prefix below a common affine cutoff. -/
theorem exists_affine_coeff_index_of_laurentPrefix
    (y : LaurentSeries K) (r : ℕ)
    (hLower : ∀ k < -(r : ℤ), y.coeff k = 0)
    (q : ℕ) (m : ℤ) :
    ∃ a : ℕ, 0 < a ∧ ∀ N n k : ℕ, a * (N + 1) ≤ n → k ≤ N →
      y.coeff ((q : ℤ) * (k : ℤ) + m) = 0 ∨
        ∃ j ≤ n, y.coeff ((q : ℤ) * (k : ℤ) + m) = y.coeff ((j : ℤ) - r) := by
  let a := q + m.natAbs + r + 1
  have ha : 0 < a := by dsimp [a]; omega
  have hqa : q ≤ a := by dsimp [a]; omega
  have hTail : m.natAbs + r ≤ a := by dsimp [a]; omega
  have hm : m ≤ (m.natAbs : ℤ) := by cases m <;> simp <;> omega
  refine ⟨a, ha, ?_⟩
  intro N n k hCutoff hk
  let z : ℤ := (q : ℤ) * (k : ℤ) + m
  by_cases hz : z < -(r : ℤ)
  · exact Or.inl (hLower z hz)
  · let j := (z + (r : ℤ)).toNat
    have hj : (j : ℤ) = z + (r : ℤ) := Int.toNat_of_nonneg (by omega)
    have hMul : (q : ℤ) * (k : ℤ) ≤ (q : ℤ) * (N : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (Int.natCast_nonneg q)
    have hLimit : q * N + (m.natAbs + r) ≤ a * (N + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right N hqa) hTail
    have hLimitInt : (q : ℤ) * (N : ℤ) + ((m.natAbs : ℤ) + (r : ℤ)) ≤ (a * (N + 1) : ℕ) := by
      exact_mod_cast hLimit
    have hjLe : j ≤ a * (N + 1) := by
      have h := add_le_add hMul (add_le_add_right hm (r : ℤ))
      dsimp [z] at hj
      omega
    have hz' : z = (j : ℤ) - r := by omega
    exact Or.inr ⟨j, hjLe.trans hCutoff, congrArg y.coeff hz'⟩

/-- Every sampled coefficient is cleared by the same integer as its
original Laurent prefix, with one affine increase in the cutoff. -/
theorem exists_affine_integral_prefix_of_laurentPrefix
    (y : LaurentSeries K) (r : ℕ)
    (hLower : ∀ k < -(r : ℤ), y.coeff k = 0)
    (q : ℕ) (m : ℤ) :
    ∃ a : ℕ, 0 < a ∧ ∀ N n k : ℕ, a * (N + 1) ≤ n → k ≤ N →
      ∀ c : K, (∀ j : ℕ, j ≤ n → IsIntegral ℤ (c * y.coeff ((j : ℤ) - r))) →
        IsIntegral ℤ (c * y.coeff ((q : ℤ) * (k : ℤ) + m)) := by
  obtain ⟨a, ha, hIndex⟩ := exists_affine_coeff_index_of_laurentPrefix y r hLower q m
  refine ⟨a, ha, fun N n k hN hk c hDen => ?_⟩
  rcases hIndex N n k hN hk with hZero | ⟨j, hj, hCoeff⟩
  · rw [hZero, mul_zero]
    exact isIntegral_zero
  · rw [hCoeff]
    exact hDen j hj

end EValuesFactorization
