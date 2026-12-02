import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic

/-! Injectivity on leading coefficients detects each Laurent filtration step. -/

namespace EValuesFactorization

variable {V W : Type*} [Zero V] [Zero W]

/-- In a lower-bounded Laurent expansion, an operator with injective
leading term neither creates nor removes a first nonzero coefficient. -/
theorem forall_lt_eq_zero_iff_of_injective_leading_term
    (f : ℤ → V) (g : ℤ → W) (D : ℤ → V → W)
    {a b : ℤ} (hLower : ∀ n < a, f n = 0)
    (hInjective : ∀ n, Function.Injective (D n)) (hZero : ∀ n, D n 0 = 0)
    (hLeading : ∀ n, (∀ m < n, f m = 0) → g n = D n (f n)) :
    (∀ n < b, g n = 0) ↔ (∀ n < b, f n = 0) := by
  have hIndex (n : ℤ) (hn : a ≤ n) : ∃ k : ℕ, n = a + (k : ℤ) := by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    exact ⟨k, by omega⟩
  constructor
  · intro hg
    have hNat (k : ℕ) : a + (k : ℤ) < b → f (a + (k : ℤ)) = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have hSmall (m : ℤ) (hm : m < a + (k : ℤ)) : f m = 0 := by
          by_cases hma : m < a
          · exact hLower m hma
          · obtain ⟨j, rfl⟩ := hIndex m (le_of_not_gt hma)
            exact ih j (by omega) (hm.trans hk)
        apply hInjective (a + (k : ℤ))
        rw [← hLeading _ hSmall, hg _ hk, hZero]
    intro n hn
    by_cases hna : n < a
    · exact hLower n hna
    · obtain ⟨k, rfl⟩ := hIndex n (le_of_not_gt hna)
      exact hNat k hn
  · intro hf n hn
    rw [hLeading n (fun m hm => hf m (hm.trans hn)), hf n hn, hZero]

end EValuesFactorization
