import EValuesFactorization.RamifiedExponentClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A common rational shift makes every exponent eligible for the nonintegral Fourier transform. -/

namespace EValuesFactorization

/-- A finite family of rational exponents has a common Kummer shift that
avoids all integral exponents. The shift preserves differences of classes. -/
theorem exists_nonintegral_fourierExponentShift {b : Type*} [Fintype b] (a : b → ℚ) :
    ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ (i : b) (r : ℤ), a i + c ≠ (r : ℚ) := by
  classical
  let n := ∏ i, (a i).den
  have hn : 0 < n := Finset.prod_pos fun i _ => (a i).pos
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hn
  let c : ℚ := 1 / ((n : ℚ) + 1)
  have hc : 0 < c := one_div_pos.mpr (by linarith)
  have hnc : (n : ℚ) * c < 1 := by
    change (n : ℚ) * (1 / ((n : ℚ) + 1)) < 1
    rw [mul_one_div]
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hc1 : c < 1 := by
    apply lt_of_le_of_lt _ hnc
    exact le_mul_of_one_le_left hc.le (by exact_mod_cast hn)
  refine ⟨c, hc, hc1, ?_⟩
  intro i r h
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  have hNQ : (n : ℚ) = ((a i).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
  have hScaled : (n : ℚ) * a i = (((a i).num * (q : ℤ) : ℤ) : ℚ) := by
    have hDen : ((a i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a i).den_nz
    calc
      _ = ((a i).den : ℚ) * (q : ℚ) * ((a i).num / ((a i).den : ℚ)) := by
        rw [Rat.num_div_den, hNQ]
      _ = _ := by
        rw [Int.cast_mul, Int.cast_natCast]
        field_simp
        <;> ring
  let z : ℤ := (n : ℤ) * r - (a i).num * (q : ℤ)
  have hz : (z : ℚ) = (n : ℚ) * c := by
    change (((n : ℤ) * r - (a i).num * (q : ℤ) : ℤ) : ℚ) = _
    rw [Int.cast_sub, Int.cast_mul (n : ℤ), Int.cast_natCast, ← hScaled, ← mul_sub, ← h]
    ring
  have hzPosQ : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact mul_pos hnQ hc
  have hzLtQ : (z : ℚ) < 1 := hz.trans_lt hnc
  have hzPos : (0 : ℤ) < z := by exact_mod_cast hzPosQ
  have hzLt : z < (1 : ℤ) := by exact_mod_cast hzLtQ
  omega

end EValuesFactorization
