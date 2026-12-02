import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Rational exponent differences satisfy the p-adic small-divisor condition. -/

noncomputable section

open Filter
open scoped Topology

namespace EValuesFactorization

variable (p : ℕ) [Fact p.Prime]

/-- Every nonzero integer has p-adic norm at least the reciprocal of its
ordinary absolute value. -/
theorem inv_natAbs_le_padicNorm_intCast (z : ℤ) (hz : z ≠ 0) :
    (z.natAbs : ℝ)⁻¹ ≤ ‖(z : ℚ_[p])‖ := by
  have hAbs : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hPow : p ^ padicValInt p z ≤ z.natAbs := by
    change p ^ padicValNat p z.natAbs ≤ z.natAbs
    exact Nat.le_of_dvd hAbs pow_padicValNat_dvd
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hVal := Padic.norm_eq_zpow_neg_valuation
    (Int.cast_ne_zero.mpr hz : (z : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_intCast, zpow_neg, zpow_natCast] at hVal
  rw [hVal]
  exact (inv_le_inv₀ (by exact_mod_cast hAbs) (pow_pos hpR _)).mpr (by exact_mod_cast hPow)

/-- A rational exponent has only polynomially small differences from integers
in the p-adic norm. The bound also applies when its denominator is divisible by `p`. -/
theorem padicNorm_rat_sub_intCast_lower (a : ℚ) (z : ℤ) (hz : a ≠ (z : ℚ)) :
    (((a.num.natAbs : ℝ) + (a.den : ℝ)) * ((z.natAbs : ℝ) + 1))⁻¹ ≤
      ‖(a : ℚ_[p]) - (z : ℚ_[p])‖ := by
  let w := a.num - (a.den : ℤ) * z
  have hDen : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have ha : a * (a.den : ℚ) = (a.num : ℚ) := ((div_eq_iff hDen).mp a.num_div_den).symm
  have hClear : (a - (z : ℚ)) * (a.den : ℚ) = (w : ℚ) := by
    rw [sub_mul, ha]
    push_cast [w]
    ring_nf
  have hw : w ≠ 0 := by
    intro hw₀
    have hProd := mul_ne_zero (sub_ne_zero.mpr hz) hDen
    exact hProd (hClear.trans (by simp [hw₀]))
  have hBound : w.natAbs ≤ (a.num.natAbs + a.den) * (z.natAbs + 1) := by
    have hTri : w.natAbs ≤ a.num.natAbs + a.den * z.natAbs := by
      simpa only [w, sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using
        Int.natAbs_add_le a.num (-((a.den : ℤ) * z))
    exact hTri.trans (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega)
  have hBig : (w.natAbs : ℝ) ≤ ((a.num.natAbs : ℝ) + (a.den : ℝ)) * ((z.natAbs : ℝ) + 1) := by
    exact_mod_cast hBound
  have h₀ : (0 : ℝ) < w.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hw
  have hPadic : ((a : ℚ_[p]) - (z : ℚ_[p])) * (a.den : ℚ_[p]) = (w : ℚ_[p]) := by
    exact_mod_cast hClear
  have hPadicNorm := congrArg norm hPadic
  rw [norm_mul] at hPadicNorm
  have hN : ‖(a.den : ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using (padicNormE.norm_int_le_one (p := p) (a.den : ℤ))
  calc
    _ ≤ (w.natAbs : ℝ)⁻¹ := (inv_le_inv₀ (h₀.trans_le hBig) h₀).mpr hBig
    _ ≤ ‖(w : ℚ_[p])‖ := inv_natAbs_le_padicNorm_intCast p w hw
    _ = ‖(a : ℚ_[p]) - (z : ℚ_[p])‖ * ‖(a.den : ℚ_[p])‖ := hPadicNorm.symm
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hN

/-- For a rational exponent, only finitely many integer indices can satisfy
an exponential p-adic small-divisor inequality at any fixed rate in `(0,1)`. -/
theorem padicNorm_rat_sub_intCast_gt_eventually_pow (a : ℚ) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∃ N : ℕ, ∀ z : ℤ, N ≤ z.natAbs → a ≠ (z : ℚ) →
      q ^ z.natAbs < ‖(a : ℚ_[p]) - (z : ℚ_[p])‖ := by
  let C := (a.num.natAbs : ℝ) + (a.den : ℝ)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast a.den_pos)
  have hA := tendsto_self_mul_const_pow_of_lt_one hq₀.le hq₁
  have hB := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁
  have hT : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1) * q ^ n) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul (hA.add hB) using 1
    · funext n
      dsimp
      ring_nf
    · ring_nf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually_lt_const zero_lt_one)
  refine ⟨N, fun z hz ha => ?_⟩
  have h := hN z.natAbs hz
  have hPos : 0 < C * ((z.natAbs : ℝ) + 1) := mul_pos hC (by positivity)
  apply lt_of_lt_of_le _ (padicNorm_rat_sub_intCast_lower p a z ha)
  rw [inv_eq_one_div, lt_div_iff₀ hPos, mul_comm]
  exact h

end EValuesFactorization
