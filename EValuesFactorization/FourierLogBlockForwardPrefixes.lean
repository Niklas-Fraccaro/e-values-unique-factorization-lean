import EValuesFactorization.FourierLogBlockRadius
import LogJetLCMExponential
import WideEIntegralClosed.RationalBinomialArithmetic

/-! Geometric costs for the actual Fourier prefactor from factorial-normalized prefixes. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

private theorem normalizedRisingPochhammer_eq_falling_at_neg (a : K) (n : ℕ) :
    Polynomial.C ((n.factorial : K)⁻¹) * shiftedRisingPochhammer a n =
      Polynomial.C ((-1 : K) ^ n) *
        (normalizedFallingSymbol (K := K) n).comp (-X + Polynomial.C (-(a + 1))) := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_C, shiftedRisingPochhammer, eval_comp, eval_add, eval_X, eval_neg,
    normalizedFallingSymbol]
  rw [show x + (a + 1) = -(-x + -(a + 1)) from by ring,
    ascPochhammer_eval_neg_eq_descPochhammer]
  ring

omit [CharZero K] in
private theorem comp_linear_shift {P : K[X]} (x c : K) :
    P.comp (Polynomial.C c * X + Polynomial.C x) =
      (P.comp (X + Polynomial.C x)).comp (Polynomial.C c * X) := by
  rw [comp_assoc, add_comp, X_comp, C_comp]

/-- In every fixed log degree, the Fourier symbol divided by factorial has a
common prefix denominator with exponential growth. -/
theorem exists_shiftedRisingPochhammer_factorial_prefix_multiplier (a : ℚ) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ n ≤ N, ∀ k ≤ d, IsIntegral ℤ ((D : K) *
        ((n.factorial : K)⁻¹ * (shiftedRisingPochhammer (a : K) n).coeff k)) := by
  obtain ⟨B, hB, hPrefix⟩ := binomialPrefixDenominators_ratCast (K := K) (-(a + 1))
  refine ⟨B * 16 ^ d, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num)), ?_⟩
  intro N
  obtain ⟨D, hD, hSize, hInt⟩ := hPrefix N
  let L := logJetLCM N
  have hL : 0 < L := logJetLCM_pos N
  refine ⟨D * L ^ d, Nat.mul_pos hD (pow_pos hL _), ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, mul_pow]
    apply mul_le_mul hSize _ (by positivity) (by positivity)
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) ((logJetLCM_real_le_sixteen_pow N).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))) d
  · intro n hn k hk
    let x := -((a : K) + 1)
    let P := normalizedFallingSymbol (K := K) n
    let Q := P.comp (X + Polynomial.C x)
    have hChoose (j : ℕ) (hj : j ≤ N) : IsIntegral ℤ ((D : K) * Ring.choose x j) := by
      simpa only [x, Rat.cast_neg, Rat.cast_add, Rat.cast_one, field_choose_eq_descPochhammer_div]
        using hInt j hj
    have hJet := normalizedFallingSymbol_translate_dilate_integral x (D : K) L N n hn
      (logJetLCM_dvd N) hChoose k
    rw [coeff_C_mul, comp_linear_shift, comp_C_mul_X_coeff] at hJet
    have hDilation : IsIntegral ℤ (((D * L ^ d : ℕ) : K) * Q.coeff k) := by
      have h := hJet.mul (ordinaryJet_natCast_integral (K := K) (L ^ (d - k)))
      have hPow : (L : K) ^ (d - k) * (L : K) ^ k = (L : K) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      convert h using 1
      change ((D * L ^ d : ℕ) : K) * Q.coeff k =
        ((D : K) * (Q.coeff k * (L : K) ^ k)) * ((L ^ (d - k) : ℕ) : K)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← hPow]
      ring
    have hSymbol : (n.factorial : K)⁻¹ * (shiftedRisingPochhammer (a : K) n).coeff k =
        (-1 : K) ^ n * (Q.coeff k * (-1 : K) ^ k) := by
      rw [← coeff_C_mul, normalizedRisingPochhammer_eq_falling_at_neg, coeff_C_mul]
      have hNeg : P.comp (-X + Polynomial.C x) = Q.comp (Polynomial.C (-1 : K) * X) := by
        simpa only [Q, Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul] using
          (comp_linear_shift (P := P) x (-1 : K))
      change (-1 : K) ^ n * (P.comp (-X + Polynomial.C x)).coeff k = _
      rw [hNeg, comp_C_mul_X_coeff]
    rw [hSymbol]
    have hNeg : IsIntegral ℤ (-1 : K) := isIntegral_one.neg
    convert ((hNeg.pow n).mul hDilation).mul (hNeg.pow k) using 1
    ring

/-- The positive log-free coefficients of the actual Fourier block inherit
prefix denominators from the factorial-normalized source, at a geometric cost. -/
theorem exists_fourierLogBlockEquiv_forward_prefix_multiplier
    (a : ℚ) (ha : ∀ z : ℤ, (a : K) ≠ (z : K)) (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ (N + 1) ∧
      ∀ (s : LaurentSeries (Polynomial K)) (n : ℕ), n ≤ N → (s.coeff n).natDegree ≤ d →
        ∀ c : K, (∀ k ≤ d, IsIntegral ℤ (c * ((n.factorial : K) * (s.coeff n).coeff k))) →
          IsIntegral ℤ ((D : K) * c * (((fourierLogBlockEquiv (a : K) ha s).coeff
            ((n : ℤ) + 1)).coeff 0)) := by
  obtain ⟨B, hB, hPrefix⟩ := exists_shiftedRisingPochhammer_factorial_prefix_multiplier (K := K) a d
  refine ⟨B, hB, fun N => ?_⟩
  obtain ⟨D, hD, hSize, hJet⟩ := hPrefix N
  refine ⟨D, hD, hSize, fun s n hn hDegree c hSource => ?_⟩
  rw [fourierLogBlockEquiv_logfree_coeff_natSucc _ _ _ n d hDegree, ← mul_assoc, Finset.mul_sum]
  apply IsIntegral.sum
  intro k hk
  have hk' : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hSign : IsIntegral ℤ (-1 : K) := isIntegral_one.neg
  have hFact : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h := (((hJet n hn k hk').mul (hSource k hk')).mul (hSign.pow n)).mul
    (ordinaryJet_natCast_integral (K := K) k.factorial)
  convert h using 1
  field_simp
  ring

end EValuesFactorization
