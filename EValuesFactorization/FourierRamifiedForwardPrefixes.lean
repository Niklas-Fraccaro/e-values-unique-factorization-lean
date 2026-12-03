import EValuesFactorization.FourierLogBlockForwardPrefixes
import EValuesFactorization.NormalizedRationalSeriesDenominators
import Stage38FormalRamification

/-! Prefix denominators for the entire shifted ramified Fourier entry. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- Every coefficient through a fixed cutoff in the shifted ramified log-free
Fourier block is cleared from the factorial-normalized source prefix. The fixed
principal part and the congruence classes contribute a geometric multiplier. -/
theorem exists_ramified_fourierLogBlockEquiv_forward_prefix_multiplier
    (q : ℕ) (hq : q ≠ 0) (m : ℤ)
    (a : ℚ) (ha : ∀ z : ℤ, (a : K) ≠ (z : K))
    (s : LaurentSeries (Polynomial K)) (d : ℕ) (hDegree : ∀ n : ℕ, (s.coeff n).natDegree ≤ d) :
    let u := (fourierLogBlockEquiv (a : K) ha s).map (Polynomial.lcoeff K 0)
    let V := single m (1 : K) * stage38_laurentRamification q hq u
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ c : ℕ, (∀ n ≤ N + m.natAbs, ∀ k ≤ d,
        IsIntegral ℤ ((c : K) * ((n.factorial : K) * (s.coeff n).coeff k))) →
      ∀ z : ℤ, z ≤ (N : ℤ) → IsIntegral ℤ ((D : K) * (c : K) * V.coeff z) := by
  let u := (fourierLogBlockEquiv (a : K) ha s).map (Polynomial.lcoeff K 0)
  let V := single m (1 : K) * stage38_laurentRamification q hq u
  let M := u.order.natAbs
  classical
  let S : Finset K := (Finset.univ : Finset (Fin (M + 1))).image fun i => u.coeff (-(i.val : ℤ))
  obtain ⟨C, hC, hLow⟩ := exists_positive_integral_multiplier_finset S
  have hLowIntegral (l : ℤ) (hl : l ≤ 0) : IsIntegral ℤ ((C : K) * u.coeff l) := by
    by_cases h : l < -(M : ℤ)
    · have hZero : u.coeff l = 0 := coeff_eq_zero_of_lt_order (by dsimp only [M] at h; omega)
      simp [hZero, isIntegral_zero]
    · let i := (-l).toNat
      have hi : (i : ℤ) = -l := Int.toNat_of_nonneg (by omega)
      have hiM : i < M + 1 := by omega
      have hEq : l = -(i : ℤ) := by omega
      apply hLow
      exact Finset.mem_image.mpr ⟨⟨i, hiM⟩, Finset.mem_univ _, congrArg u.coeff hEq.symm⟩
  obtain ⟨B, hB, hPrefix⟩ := exists_fourierLogBlockEquiv_forward_prefix_multiplier (K := K) a ha d
  let A : ℝ := (C : ℝ) * B ^ m.natAbs
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hB)
  refine ⟨A * B, one_le_mul_of_one_le_of_one_le hA hB, fun N => ?_⟩
  obtain ⟨D, hD, hSize, hInt⟩ := hPrefix (N + m.natAbs)
  refine ⟨C * D, Nat.mul_pos hC hD, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_pow]
    have h₁ : A ≤ A ^ (N + 1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hA (Nat.succ_le_succ (Nat.zero_le N)))
    calc
      (C : ℝ) * (D : ℝ) ≤ (C : ℝ) * B ^ ((N + m.natAbs) + 1) :=
        mul_le_mul_of_nonneg_left hSize (by positivity)
      _ = A * B ^ (N + 1) := by
        rw [show (N + m.natAbs) + 1 = m.natAbs + (N + 1) by omega, pow_add]
        exact (mul_assoc _ _ _).symm
      _ ≤ A ^ (N + 1) * B ^ (N + 1) := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · intro c hSource z hz
    change IsIntegral ℤ ((↑(C * D) : K) * (c : K) * V.coeff z)
    rw [show V.coeff z = (stage38_laurentRamification q hq u).coeff (z - m) by
      change (single m (1 : K) * stage38_laurentRamification q hq u).coeff z = _
      conv_lhs => rw [show z = (z - m) + m by omega, coeff_single_mul_add, one_mul]]
    by_cases h : z - m ∈ Set.range (stage38_exponentScale q)
    · obtain ⟨l, hl⟩ := h
      change (q : ℤ) * l = z - m at hl
      rw [← hl, stage38_laurentRamification_coeff]
      by_cases hl₀ : l ≤ 0
      · convert (hLowIntegral l hl₀).mul (ordinaryJet_natCast_integral (K := K) (D * c)) using 1
        push_cast
        ring
      · let n := (l - 1).toNat
        have hn : (n : ℤ) + 1 = l := by
          have hCast := Int.toNat_of_nonneg (show 0 ≤ l - 1 by omega)
          dsimp only [n]
          omega
        have hlq : l ≤ (q : ℤ) * l := by
          simpa using mul_le_mul_of_nonneg_right
            (show (1 : ℤ) ≤ q by exact_mod_cast Nat.pos_of_ne_zero hq) (le_of_not_ge hl₀)
        have hm : -(m.natAbs : ℤ) ≤ m := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le m
        have hnN : n ≤ N + m.natAbs := by omega
        have hu : u.coeff l = ((fourierLogBlockEquiv (a : K) ha s).coeff ((n : ℤ) + 1)).coeff 0 := by
          rw [hn]
          rfl
        rw [hu]
        convert (ordinaryJet_natCast_integral (K := K) C).mul
          (hInt s n hnN (hDegree n) (c : K) (hSource n hnN)) using 1
        push_cast
        ring
    · rw [stage38_laurentRamification_coeff_outside q hq u _ h, mul_zero]
      exact isIntegral_zero

end EValuesFactorization
