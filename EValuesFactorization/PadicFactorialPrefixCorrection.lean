import EValuesFactorization.BombieriGalochkinSummation
import EValuesFactorization.PadicFactorialRate

/-! The finite factorial correction in the generic radius bound. -/

noncomputable section

open scoped NNReal

namespace EValuesFactorization

theorem neg_log_norm_natCast_padic (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    -Real.log ‖(m : ℚ_[p])‖ = (padicValNat p m : ℝ) * Real.log (p : ℝ) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm.ne'), Padic.valuation_natCast,
    Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]

private theorem factorial_valuation_defect_le (p : ℕ) [Fact p.Prime] {N : ℕ} (hPN : p ≤ N) :
    ((N : ℝ) / ((p : ℝ) - 1) - padicValNat p N.factorial) * Real.log (p : ℝ) ≤
      2 * dworkRobbaPrimeLogCorrection p N := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hN := hp.pos.trans_le hPN
  have hLeg := congrArg (fun m : ℕ => (m : ℝ)) (sub_one_mul_padicValNat_factorial (p := p) N)
  simp only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le p N)] at hLeg
  have hR : (N : ℝ) / ((p : ℝ) - 1) - padicValNat p N.factorial =
      ((p.digits N).sum : ℝ) / ((p : ℝ) - 1) := by
    apply (eq_div_iff (sub_pos.mpr hpR).ne').mpr
    calc
      _ = (N : ℝ) - ((p : ℝ) - 1) * (padicValNat p N.factorial : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hpR).ne', mul_comm (padicValNat p N.factorial : ℝ)]
      _ = _ := by linarith
  have hSum : (p.digits N).sum ≤ (p.digits N).length * (p - 1) := by
    simpa only [nsmul_eq_mul] using List.sum_le_card_nsmul (p.digits N) (p - 1)
      (fun j hj => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hj))
  have hSumR : ((p.digits N).sum : ℝ) ≤ ((p.digits N).length : ℝ) * ((p : ℝ) - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] using
      (Nat.cast_le.mpr hSum : ((p.digits N).sum : ℝ) ≤ ((p.digits N).length * (p - 1) : ℕ))
  have hLength : ((p.digits N).length : ℝ) ≤ 2 * (Nat.log p N : ℝ) := by
    rw [Nat.digits_len p N hp.one_lt hN.ne', Nat.cast_add, Nat.cast_one]
    have hLog : (1 : ℝ) ≤ Nat.log p N := by exact_mod_cast Nat.log_pos hp.one_lt hPN
    linarith
  rw [hR, dworkRobbaPrimeLogCorrection, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((div_le_iff₀ (sub_pos.mpr hpR)).mpr hSumR).trans hLength)
    (Real.log_nonneg hpR.le)

/-- At primes through the cutoff the finite factorial correction sums like
the logarithm of the prefix least common multiple. -/
theorem mul_radiusDefect_le_of_padicFactorialPrefix (p : ℕ) [Fact p.Prime]
    {N : ℕ} (hPN : p ≤ N) {H : ℝ≥0} (hH : 1 ≤ H) :
    (N : ℝ) * radiusDefect 1 (min 1 (↑(padicFactorialRadius p *
      ((H * ‖(N.factorial : ℚ_[p])‖₊) ^ (1 / (N : ℝ)))⁻¹ : ℝ≥0) : ℝ)) ≤
        Real.log (H : ℝ) + 2 * dworkRobbaPrimeLogCorrection p N := by
  have hp : p.Prime := Fact.out
  have hN := hp.pos.trans_le hPN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hHpos : 0 < (H : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hH)
  let α : ℝ := ↑(padicFactorialRadius p * ((H * ‖(N.factorial : ℚ_[p])‖₊) ^ (1 / (N : ℝ)))⁻¹ : ℝ≥0)
  have hCap : radiusDefect 1 (min 1 α) = max 0 (-Real.log α) := by
    by_cases h : α ≤ 1
    · rw [min_eq_right h, radiusDefect, one_div, Real.log_inv]
    · rw [min_eq_left (le_of_not_ge h), radiusDefect, div_one, Real.log_one,
        max_eq_left (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge h))), max_self]
  have hFact : 0 < ‖(N.factorial : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
  have hPi : (0 : ℝ) < padicFactorialRadius p := by exact_mod_cast padicFactorialRadius_pos p
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hLogPi : Real.log (padicFactorialRadius p : ℝ) = -(1 / ((p : ℝ) - 1)) * Real.log (p : ℝ) := by
    simp only [padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast, Real.log_rpow hpR]
  have hLog : (N : ℝ) * (-Real.log α) =
      Real.log (H : ℝ) + ((N : ℝ) / ((p : ℝ) - 1) - padicValNat p N.factorial) * Real.log (p : ℝ) := by
    dsimp only [α]
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_rpow, coe_nnnorm]
    rw [Real.log_mul hPi.ne' (inv_ne_zero (Real.rpow_pos_of_pos (mul_pos hHpos hFact) _).ne'),
      Real.log_inv, Real.log_rpow (mul_pos hHpos hFact), Real.log_mul hHpos.ne' hFact.ne', hLogPi]
    have hV := neg_log_norm_natCast_padic p (Nat.factorial_pos N)
    have hVF : Real.log ‖(N.factorial : ℚ_[p])‖ = -(padicValNat p N.factorial : ℝ) * Real.log (p : ℝ) := by
      linarith
    have hPrime : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [hVF]
    field_simp [hNR.ne', (sub_pos.mpr hPrime).ne'] <;> ring
  change (N : ℝ) * radiusDefect 1 (min 1 α) ≤ _
  rw [hCap, mul_max_of_nonneg _ _ hNR.le, mul_zero]
  exact max_le (add_nonneg (Real.log_nonneg (by exact_mod_cast hH))
      (mul_nonneg zero_le_two (dworkRobbaPrimeLogCorrection_nonneg p N)))
    (hLog.trans_le (add_le_add_left (factorial_valuation_defect_le p hPN) _))

end EValuesFactorization
