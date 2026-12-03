import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Choose a common ramification degree for finitely many distinct rational exponent classes. -/

namespace EValuesFactorization

/-- Put all exponents over a common positive denominator. Distinct classes
modulo the integers have distinct numerator residues at that denominator. -/
theorem exists_ramifiedExponentClasses {b : Type*} [Fintype b] (a : b → ℚ)
    (hDistinct : ∀ ⦃i j⦄, i ≠ j → ∀ r : ℤ, a i - a j ≠ (r : ℚ)) :
    ∃ (n : ℕ) (m : b → ℤ), n ≠ 0 ∧ (∀ i, (m i : ℚ) / (n : ℚ) = a i) ∧
      Function.Injective fun i => m i % (n : ℤ) := by
  classical
  let n := ∏ i, (a i).den
  have hn : n ≠ 0 := (Finset.prod_pos fun i _ => (a i).pos).ne'
  have hD (i : b) : (a i).den ∣ n := Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  choose s hs using hD
  let m := fun i => (a i).num * (s i : ℤ)
  have hValue (i : b) : (m i : ℚ) / (n : ℚ) = a i := by
    have hPos : s i ≠ 0 := fun h => hn (by rw [hs i, h, mul_zero])
    change (↑((a i).num * (s i : ℤ)) : ℚ) / (n : ℚ) = a i
    rw [Int.cast_mul, Int.cast_natCast, hs i, Nat.cast_mul,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hPos), Rat.num_div_den]
  refine ⟨n, m, hn, hValue, ?_⟩
  intro i j hResidue
  by_contra hij
  let r := m i / (n : ℤ) - m j / (n : ℤ)
  have hDiff : m i - m j = (n : ℤ) * r := by
    change m i % (n : ℤ) = m j % (n : ℤ) at hResidue
    calc
      _ = (m i % (n : ℤ) + (n : ℤ) * (m i / (n : ℤ))) -
          (m j % (n : ℤ) + (n : ℤ) * (m j / (n : ℤ))) := by
        rw [Int.emod_add_ediv, Int.emod_add_ediv]
      _ = _ := by rw [hResidue]; dsimp only [r]; ring
  apply hDistinct hij r
  rw [← hValue i, ← hValue j, ← sub_div, ← Int.cast_sub, hDiff, Int.cast_mul, Int.cast_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

end EValuesFactorization
