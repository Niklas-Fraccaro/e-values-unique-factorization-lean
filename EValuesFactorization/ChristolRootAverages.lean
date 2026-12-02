import Mathlib.Algebra.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Finite root-of-unity averages in Christol's weak Frobenius construction. -/

noncomputable section

open Finset

namespace EValuesFactorization

section Algebraic

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {ζ : K}

/-- Averaging the `n`th powers of all powers of a primitive root projects onto
the indices divisible by its order. -/
theorem average_primitiveRoot_pow (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (n : ℕ) :
    (m : K)⁻¹ * (∑ i ∈ range m, (ζ ^ i) ^ n) = if m ∣ n then 1 else 0 := by
  have hCast : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hReorder : (∑ i ∈ range m, (ζ ^ i) ^ n) = ∑ i ∈ range m, (ζ ^ n) ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hReorder]
  by_cases hn : m ∣ n
  · rw [if_pos hn, (hζ.pow_eq_one_iff_dvd n).mpr hn]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hCast
  · have hζn : ζ ^ n ≠ 1 := fun h => hn ((hζ.pow_eq_one_iff_dvd n).mp h)
    rw [if_neg hn, geom_sum_eq hζn, ← pow_mul, mul_comm n m, pow_mul, hζ.pow_eq_one]
    simp

/-- The averaged shifted powers have an explicit integer formula. The division
by the order of the root group is eliminated by orthogonality. -/
theorem average_primitiveRoot_sub_one_pow (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (n : ℕ) :
    (m : K)⁻¹ * (∑ i ∈ range m, (ζ ^ i - 1) ^ n) =
      ∑ j ∈ range (n + 1), if m ∣ j then (-1 : K) ^ (j + n) * (n.choose j : K) else 0 := by
  have hExpand (i : ℕ) : (ζ ^ i - 1) ^ n =
      ∑ j ∈ range (n + 1), (ζ ^ i) ^ j * ((-1 : K) ^ (j + n) * (n.choose j : K)) := by
    rw [sub_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
    ring
  simp only [hExpand]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← mul_assoc, average_primitiveRoot_pow hζ hm j]
  split_ifs <;> simp

/-- The finite averaging weights are integer casts, including when the root
order is the residue characteristic. -/
theorem average_primitiveRoot_sub_one_pow_isInt (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (n : ℕ) :
    ∃ b : ℤ, (m : K)⁻¹ * (∑ i ∈ range m, (ζ ^ i - 1) ^ n) = (b : K) := by
  let b := ∑ j ∈ range (n + 1), if m ∣ j then (-1 : ℤ) ^ (j + n) * (n.choose j : ℤ) else 0
  refine ⟨b, ?_⟩
  rw [average_primitiveRoot_sub_one_pow hζ hm]
  change _ = (Int.castRingHom K) b
  dsimp only [b]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

end Algebraic

section Padic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {ζ : K}

private theorem norm_sub_one_pow_le_of_norm_eq_one {u : K} (hu : ‖u‖ = 1) (n : ℕ) :
    ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  have hSum : ‖∑ i ∈ range n, u ^ i‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [sum_range_succ]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans
        exact max_le ih (by simp only [norm_pow, hu, one_pow, le_refl])
  rw [← geom_sum_mul u n, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hSum

omit [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
private theorem norm_primitiveRoot_eq_one (h : IsPrimitiveRoot ζ p) : ‖ζ‖ = 1 := by
  have hp : p.Prime := Fact.out
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp (by
    rw [← norm_pow, h.pow_eq_one, norm_one, one_pow])

/-- Every primitive pth-root difference has its `(p-1)`st norm power equal
to the norm of `p`. -/
theorem norm_primitiveRoot_sub_one_pow (hζ : IsPrimitiveRoot ζ p) :
    ‖ζ - 1‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hN : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hPrim : IsPrimitiveRoot ζ (p - 1 + 1) := by simpa only [hN] using hζ
  have hProd := congrArg norm (hPrim.prod_one_sub_pow_eq_order)
  rw [norm_prod] at hProd
  have hFactors (i : ℕ) (hi : i ∈ range (p - 1)) : ‖1 - ζ ^ (i + 1)‖ = ‖ζ - 1‖ := by
    have hlt : i + 1 < p := by have := mem_range.mp hi; omega
    have hcop : (i + 1).Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h))).symm
    have hP := hζ.pow_of_coprime (i + 1) hcop
    obtain ⟨j, _, hj⟩ := hP.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [norm_sub_rev]
    refine le_antisymm (norm_sub_one_pow_le_of_norm_eq_one (norm_primitiveRoot_eq_one hζ) _) ?_
    conv_lhs => rw [← hj]
    exact norm_sub_one_pow_le_of_norm_eq_one (norm_primitiveRoot_eq_one hP) _
  have hConst : (∏ i ∈ range (p - 1), ‖1 - ζ ^ (i + 1)‖) = ‖ζ - 1‖ ^ (p - 1) := by
    calc
      _ = ∏ i ∈ range (p - 1), ‖ζ - 1‖ := prod_congr rfl hFactors
      _ = _ := by rw [prod_const, card_range]
  rw [hConst] at hProd
  calc
    _ = ‖((p - 1 : ℕ) : K) + 1‖ := hProd
    _ = ‖(p : K)‖ := by
      have hCast : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : K)) hN
      rw [hCast]
    _ = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', padicNormE.norm_p]

/-- The factorial-normalized shifted powers in the Frobenius average
have norm at most one. -/
theorem norm_primitiveRoot_sub_one_pow_div_factorial_le_one [CharZero K]
    (hζ : IsPrimitiveRoot ζ p) (n : ℕ) :
    ‖(ζ - 1) ^ n / (n.factorial : K)‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hD : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hFactK : 0 < ‖(n.factorial : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ hFactK).mpr
  rw [one_mul]
  apply (pow_le_pow_iff_left₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _) hD.ne').mp
  have hFactP := Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast, zpow_neg, zpow_natCast, ← inv_pow] at hFactP
  have hVal : padicValNat p n.factorial * (p - 1) ≤ n := by
    rw [Nat.mul_comm (padicValNat p n.factorial) (p - 1), sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  have hpi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  calc
    (‖ζ - 1‖ ^ n) ^ (p - 1) = ((p : ℝ)⁻¹) ^ n := by
      rw [← pow_mul, Nat.mul_comm n (p - 1), pow_mul, norm_primitiveRoot_sub_one_pow hζ]
    _ ≤ ((p : ℝ)⁻¹) ^ (padicValNat p n.factorial * (p - 1)) :=
      pow_le_pow_of_le_one (by positivity) hpi hVal
    _ = ‖(n.factorial : K)‖ ^ (p - 1) := by
      rw [pow_mul, ← hFactP, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

end Padic

end EValuesFactorization
