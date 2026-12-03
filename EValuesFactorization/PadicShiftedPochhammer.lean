import EValuesFactorization.PadicFactorialRate
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! The p-adic rate of the rational shifted Pochhammer factors in Lemma 6. -/

noncomputable section

open Filter Finset Polynomial
open scoped Topology NNReal ENNReal

namespace EValuesFactorization

/-- Prefix counts in a coprime arithmetic progression differ from the
corresponding division quotient by at most one. -/
theorem card_dvd_arithmetic_progression_bounds (q B : ℕ) (hq : 0 < q)
    (hB : B.Coprime q) (A : ℤ) (n : ℕ) :
    n / q ≤ ((range n).filter (fun i : ℕ => (q : ℤ) ∣ A + (B : ℤ) * (i : ℤ))).card ∧
      ((range n).filter (fun i : ℕ => (q : ℤ) ∣ A + (B : ℤ) * (i : ℤ))).card ≤ n / q + 1 := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let s := (range n).filter (fun i : ℕ => (q : ℤ) ∣ A + (B : ℤ) * (i : ℤ))
  obtain ⟨b, hb⟩ := (ZMod.isUnit_iff_coprime B q).mpr hB
  have hCast (i : ℕ) : ((q : ℤ) ∣ A + (B : ℤ) * (i : ℤ)) ↔
      (B : ZMod q) * (i : ZMod q) = -(A : ZMod q) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast]
    constructor
    · exact eq_neg_of_add_eq_zero_right
    · intro h
      rw [h, add_neg_cancel]
  have hResidue {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) : i % q = j % q := by
    apply (ZMod.natCast_eq_natCast_iff' i j q).mp
    apply (Units.mulLeft b).injective
    change (↑b : ZMod q) * (i : ZMod q) = (↑b : ZMod q) * (j : ZMod q)
    rw [hb, (hCast i).mp (Finset.mem_filter.mp hi).2, (hCast j).mp (Finset.mem_filter.mp hj).2]
  let r := ((↑(b⁻¹) : ZMod q) * (-(A : ZMod q))).val
  have hr : r < q := ZMod.val_lt _
  have hrCast : (r : ZMod q) = (↑(b⁻¹) : ZMod q) * (-(A : ZMod q)) :=
    ZMod.natCast_zmod_val _
  constructor
  · rw [← Finset.card_range (n / q)]
    refine Finset.card_le_card_of_injOn (fun i => i * q + r) ?_ ?_
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, (hCast (i * q + r)).mpr ?_⟩
      · calc
          i * q + r < (i + 1) * q := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hr _
          _ ≤ (n / q) * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi')
          _ ≤ n := Nat.div_mul_le_self n q
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, hrCast,
          ← hb, ← mul_assoc, Units.mul_inv, one_mul]
    · intro i _ j _ hij
      exact mul_right_cancel₀ hq.ne' (Nat.add_right_cancel hij)
  · rw [← Finset.card_range (n / q + 1)]
    refine Finset.card_le_card_of_injOn (fun i => i / q) ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp
        (Finset.mem_filter.mp hi).1).le))
    · intro i hi j hj hij
      change i / q = j / q at hij
      calc
        i = i % q + q * (i / q) := (Nat.mod_add_div i q).symm
        _ = j % q + q * (j / q) := by rw [hResidue hi hj, hij]
        _ = j := Nat.mod_add_div j q

/-- The sum of valuations along a nonvanishing coprime progression is
within a logarithmic error of the valuation of factorial. -/
theorem padicValInt_arithmetic_progression_sum_bounds (p : ℕ) [Fact p.Prime]
    (A : ℤ) (B n M : ℕ) (hB : ¬ p ∣ B) (hnM : n ≤ M)
    (hNonzero : ∀ i < n, A + (B : ℤ) * (i : ℤ) ≠ 0)
    (hSize : ∀ i < n, (A + (B : ℤ) * (i : ℤ)).natAbs ≤ M) :
    padicValNat p n.factorial ≤ ∑ i ∈ range n, padicValInt p (A + (B : ℤ) * (i : ℤ)) ∧
      (∑ i ∈ range n, padicValInt p (A + (B : ℤ) * (i : ℤ))) ≤
        padicValNat p n.factorial + Nat.log p M := by
  classical
  have hp : p.Prime := Fact.out
  let t := Ico 1 (Nat.log p M + 1)
  let a (i : ℕ) := A + (B : ℤ) * (i : ℤ)
  have hCount (i : ℕ) (hi : i ∈ range n) :
      padicValInt p (a i) = ∑ j ∈ t, if (p ^ j : ℤ) ∣ a i then 1 else 0 := by
    have hi' := mem_range.mp hi
    have hPos : 0 < (a i).natAbs := Int.natAbs_pos.mpr (hNonzero i hi')
    have hLog : Nat.log p (a i).natAbs < Nat.log p M + 1 :=
      (Nat.log_mono_right (hSize i hi')).trans_lt (Nat.lt_succ_self _)
    have hVal := (padicValNat_eq_emultiplicity hPos).trans
      (Nat.emultiplicity_eq_card_pow_dvd hp.ne_one hPos hLog)
    have hValNat : padicValInt p (a i) = (t.filter (fun j => p ^ j ∣ (a i).natAbs)).card := by
      exact_mod_cast hVal
    rw [hValNat, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDvd : (p ^ j : ℤ) ∣ a i ↔ p ^ j ∣ (a i).natAbs := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
    simp only [hDvd]
  have hSum :
      (∑ i ∈ range n, padicValInt p (a i)) =
        ∑ j ∈ t, ((range n).filter (fun i => (p ^ j : ℤ) ∣ a i)).card := by
    calc
      _ = ∑ i ∈ range n, ∑ j ∈ t, if (p ^ j : ℤ) ∣ a i then 1 else 0 :=
        Finset.sum_congr rfl hCount
      _ = ∑ j ∈ t, ∑ i ∈ range n, if (p ^ j : ℤ) ∣ a i then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.card_filter]
  have hBounds (j : ℕ) :
      n / p ^ j ≤ ((range n).filter (fun i => (p ^ j : ℤ) ∣ a i)).card ∧
        ((range n).filter (fun i => (p ^ j : ℤ) ∣ a i)).card ≤ n / p ^ j + 1 := by
    have hCoprime : B.Coprime p := (hp.coprime_iff_not_dvd.mpr hB).symm
    simpa only [a, Nat.cast_pow] using
      card_dvd_arithmetic_progression_bounds (p ^ j) B (pow_pos hp.pos j) (hCoprime.pow_right j) A n
  have hFact :
      padicValNat p n.factorial = ∑ j ∈ t, n / p ^ j :=
    padicValNat_factorial ((Nat.log_mono_right hnM).trans_lt (Nat.lt_succ_self _))
  change padicValNat p n.factorial ≤ ∑ i ∈ range n, padicValInt p (a i) ∧
    (∑ i ∈ range n, padicValInt p (a i)) ≤ padicValNat p n.factorial + Nat.log p M
  rw [hSum, hFact]
  constructor
  · exact Finset.sum_le_sum fun j _ => (hBounds j).1
  · calc
      _ ≤ ∑ j ∈ t, (n / p ^ j + 1) := Finset.sum_le_sum fun j _ => (hBounds j).2
      _ = _ := by simp [t, Finset.sum_add_distrib]

private def shiftedPochhammerTerm (a : ℚ) (i : ℕ) : ℤ :=
  a.num + (a.den : ℤ) + (a.den : ℤ) * (i : ℤ)

private theorem shiftedPochhammerTerm_div (a : ℚ) (i : ℕ) :
    a + 1 + (i : ℚ) = (shiftedPochhammerTerm a i : ℚ) / (a.den : ℚ) := by
  have hn : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  apply (eq_div_iff hn).mpr
  have ha : a * (a.den : ℚ) = (a.num : ℚ) := ((div_eq_iff hn).mp a.num_div_den).symm
  simp only [shiftedPochhammerTerm, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, ha, one_mul]
  ring

private theorem shiftedPochhammer_ratTerm_ne_zero (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (i : ℕ) : a + 1 + (i : ℚ) ≠ 0 := by
  intro h
  apply ha (-(i : ℤ) - 1)
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
  linarith

private theorem shiftedPochhammerTerm_ne_zero (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (i : ℕ) : shiftedPochhammerTerm a i ≠ 0 := by
  intro h
  exact shiftedPochhammer_ratTerm_ne_zero a ha i
    ((shiftedPochhammerTerm_div a i).trans (by simp [h]))

private theorem shifted_ascPochhammer_ne_zero (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) :
    (ascPochhammer ℚ n).eval (a + 1) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (shiftedPochhammer_ratTerm_ne_zero a ha n)

private theorem padicValRat_shifted_ascPochhammer_eq_sum
    (p : ℕ) [Fact p.Prime] (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den)
    (n : ℕ) :
    padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) =
      (∑ i ∈ range n, padicValInt p (shiftedPochhammerTerm a i) : ℕ) := by
  have hVal (i : ℕ) :
      padicValRat p (a + 1 + (i : ℚ)) = padicValInt p (shiftedPochhammerTerm a i) := by
    have hDenNe : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hNumNe : (shiftedPochhammerTerm a i : ℚ) ≠ 0 := by
      exact_mod_cast shiftedPochhammerTerm_ne_zero a ha i
    rw [shiftedPochhammerTerm_div a i, padicValRat.div hNumNe hDenNe, padicValRat.of_int,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hDen, Nat.cast_zero, sub_zero]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, padicValRat.mul (shifted_ascPochhammer_ne_zero a ha n)
      (shiftedPochhammer_ratTerm_ne_zero a ha n), ih, hVal, Finset.sum_range_succ, Nat.cast_add]

/-- At a prime not dividing the denominator, the shifted factorial valuation
lies between the factorial valuation and that valuation plus a logarithmic error. -/
theorem shiftedPochhammer_valuation_bounds (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) (n : ℕ) :
    let C := (a.num + (a.den : ℤ)).natAbs + a.den + 1
    (padicValNat p n.factorial : ℤ) ≤ padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) ∧
      padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) ≤
        (padicValNat p n.factorial : ℤ) + (Nat.log p (C * (n + 1)) : ℤ) := by
  let A : ℤ := a.num + (a.den : ℤ)
  let C := A.natAbs + a.den + 1
  have hn : n ≤ C * (n + 1) := by
    have hC : 1 ≤ C := by dsimp [C]; omega
    calc
      n ≤ n + 1 := Nat.le_succ _
      _ = 1 * (n + 1) := by rw [one_mul]
      _ ≤ C * (n + 1) := Nat.mul_le_mul_right _ hC
  have hSize (i : ℕ) (hi : i < n) :
      (A + (a.den : ℤ) * (i : ℤ)).natAbs ≤ C * (n + 1) := by
    calc
      _ ≤ A.natAbs + ((a.den : ℤ) * (i : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = A.natAbs + a.den * i := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ A.natAbs + a.den * n := Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
      _ ≤ C * (n + 1) := by
        dsimp only [C]
        nlinarith [Nat.zero_le (A.natAbs * n)]
  have h := padicValInt_arithmetic_progression_sum_bounds p A a.den n (C * (n + 1)) hDen hn
    (fun i _ => shiftedPochhammerTerm_ne_zero a ha i) hSize
  change _ ≤ padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) ∧
    padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) ≤
      (padicValNat p n.factorial : ℤ) + (Nat.log p (C * (n + 1)) : ℤ)
  rw [padicValRat_shifted_ascPochhammer_eq_sum p a ha hDen n]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem tendsto_nat_log_linear_div (p C : ℕ) (hp : 1 < p) (hC : 0 < C) :
    Tendsto (fun n : ℕ => (Nat.log p (C * (n + 1)) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hpLog : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUpper : Tendsto
      (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) + Real.log (2 * (C : ℝ)) / (n : ℝ)) /
        Real.log (p : ℝ))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero, zero_mul] using
      (hlog.add (hinv.const_mul (Real.log (2 * (C : ℝ))))).div_const (Real.log (p : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hM : C * (n + 1) ≠ 0 := Nat.mul_ne_zero hC.ne' (Nat.succ_ne_zero _)
    have hLog : (Nat.log p (C * (n + 1)) : ℝ) ≤
        Real.log (n : ℝ) / Real.log (p : ℝ) + Real.log (2 * (C : ℝ)) / Real.log (p : ℝ) := by
      rw [← add_div]
      apply (le_div_iff₀ hpLog).mpr
      rw [← Real.log_pow, ← Real.log_mul hnR.ne' (by positivity)]
      apply Real.log_le_log (pow_pos (zero_lt_one.trans hpR) _)
      calc
        _ ≤ ((C * (n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_log_le_self p hM
        _ ≤ _ := by
          push_cast
          calc
            (C : ℝ) * ((n : ℝ) + 1) ≤ (C : ℝ) * ((n : ℝ) + (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (add_le_add_left hnOne _) hCR.le
            _ = _ := by ring
    exact (div_le_div_of_nonneg_right hLog hnR.le).trans_eq (by ring)

/-- The normalized rational shifted Pochhammer valuation tends to the same
linear rate as factorial. -/
theorem tendsto_padicValRat_shiftedPochhammer_div (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) :
    Tendsto (fun n : ℕ => (padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / ((p : ℝ) - 1))) := by
  have hp : p.Prime := Fact.out
  let C := (a.num + (a.den : ℤ)).natAbs + a.den + 1
  have hC : 0 < C := by dsimp [C]; omega
  have hLower := tendsto_padicValNat_factorial_div p
  have hUpper := hLower.add (tendsto_nat_log_linear_div p C hp.one_lt hC)
  rw [add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · exact Eventually.of_forall fun n => by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have h := (Int.cast_le (R := ℝ)).mpr (shiftedPochhammer_valuation_bounds p a ha hDen n).1
      simpa only [Int.cast_natCast] using h
  · exact Eventually.of_forall fun n => by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have h := (Int.cast_le (R := ℝ)).mpr (shiftedPochhammer_valuation_bounds p a ha hDen n).2
      simpa only [Int.cast_add, Int.cast_natCast] using h

/-- At a prime not dividing the denominator of a nonintegral rational exponent,
the nth root of the norm of the shifted Pochhammer factor tends to the
factorial radius factor. This is the scalar factor of Fourier transfer. -/
theorem tendsto_norm_shiftedPochhammer_rpow_padic (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) :
    Tendsto (fun n : ℕ => ‖(ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1)‖ ^ (1 / (n : ℝ)))
      atTop (𝓝 (padicFactorialRadius p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hCont := (Real.continuous_const_rpow hpR.ne').tendsto (-(1 / ((p : ℝ) - 1)))
  have h := hCont.comp (tendsto_padicValRat_shiftedPochhammer_div p a ha hDen).neg
  have hEq : (padicFactorialRadius p : ℝ) = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
    simp only [padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast]
  rw [hEq]
  refine h.congr fun n => ?_
  let f : ℚ →+* ℚ_[p] := Rat.castHom _
  have hEval : (((ascPochhammer ℚ n).eval (a + 1) : ℚ) : ℚ_[p]) =
      (ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1) := by
    change f ((ascPochhammer ℚ n).eval (a + 1)) = _
    rw [← Polynomial.eval₂_at_apply f, ← Polynomial.eval_map, ascPochhammer_map, map_add, map_one]
    rfl
  change (p : ℝ) ^ (-((padicValRat p ((ascPochhammer ℚ n).eval (a + 1)) : ℝ) / (n : ℝ))) =
    ‖(ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1)‖ ^ (1 / (n : ℝ))
  rw [← hEval, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast shifted_ascPochhammer_ne_zero a ha n),
    Padic.valuation_ratCast, ← Real.rpow_intCast_mul hpR.le, Int.cast_neg]
  congr 1
  ring


/-- Multiplication by the scalar Fourier Pochhammer factors divides the
ordinary convergence radius by the factorial factor. -/
theorem radius_mul_shiftedPochhammer_padic (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) {F : Type*}
    [NontriviallyNormedField F] [NormedAlgebra ℚ_[p] F] (c : ℕ → F) :
    (FormalMultilinearSeries.ofScalars F
      (fun n => c n * (ascPochhammer F n).eval ((a : F) + 1))).radius =
      (FormalMultilinearSeries.ofScalars F c).radius / (padicFactorialRadius p : ℝ≥0∞) := by
  let g (n : ℕ) := (ascPochhammer F n).eval ((a : F) + 1)
  have hg (n : ℕ) : ‖g n‖ = ‖(ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1)‖ := by
    have hMap : algebraMap ℚ_[p] F ((ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1)) = g n := by
      rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map, map_add, map_one, map_ratCast]
    rw [← hMap, norm_algebraMap']
  let w (n : ℕ) : ℝ≥0∞ := (‖g n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0)
  let u (n : ℕ) : ℝ≥0∞ := (w n)⁻¹
  let v (n : ℕ) : ℝ≥0∞ := 1 / (‖c n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0)
  have hw : Tendsto w atTop (𝓝 (padicFactorialRadius p : ℝ≥0∞)) := by
    apply ENNReal.tendsto_coe.mpr
    have hReal : Tendsto (fun n : ℕ => ((‖g n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ))
        atTop (𝓝 (padicFactorialRadius p : ℝ)) := by
      simpa only [NNReal.coe_rpow, coe_nnnorm, hg] using
        tendsto_norm_shiftedPochhammer_rpow_padic p a ha hDen
    exact NNReal.tendsto_coe.mp hReal
  have hu : Tendsto u atTop (𝓝 ((padicFactorialRadius p : ℝ≥0∞)⁻¹)) :=
    ENNReal.tendsto_inv_iff.2 hw
  have hCoeff (b : ℕ → F) (n : ℕ) :
      ‖FormalMultilinearSeries.ofScalars F b n‖₊ = ‖b n‖₊ :=
    NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm F b n)
  have hPoint (n : ℕ) : (1 / (‖c n * g n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) =
      u n * v n := by
    rw [nnnorm_mul, NNReal.mul_rpow, ENNReal.coe_mul, one_div,
      ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl ENNReal.coe_ne_top)]
    simp only [u, v, w, one_div, mul_comm]
  change (FormalMultilinearSeries.ofScalars F (fun n => c n * g n)).radius = _
  rw [FormalMultilinearSeries.radius_eq_liminf, FormalMultilinearSeries.radius_eq_liminf]
  simp only [hCoeff, hPoint]
  rw [ENNReal.div_eq_inv_mul]
  change liminf (u * v) atTop = (padicFactorialRadius p : ℝ≥0∞)⁻¹ * liminf v atTop
  apply le_antisymm
  · have hNonzero : limsup u atTop ≠ 0 := by
      rw [hu.limsup_eq, ne_eq, ENNReal.inv_eq_zero]
      exact ENNReal.coe_ne_top
    have hFinite : limsup u atTop ≠ ⊤ := by
      rw [hu.limsup_eq, ne_eq, ENNReal.inv_eq_top]
      exact ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne'
    exact (ENNReal.liminf_mul_le (u := u) (v := v) (Or.inl hNonzero) (Or.inl hFinite)).trans_eq
      (congrArg (fun x => x * liminf v atTop) hu.limsup_eq)
  · rw [← hu.liminf_eq]
    exact ENNReal.le_liminf_mul

end EValuesFactorization
