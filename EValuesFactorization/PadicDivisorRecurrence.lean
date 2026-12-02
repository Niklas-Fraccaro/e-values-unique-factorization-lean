import EValuesFactorization.PadicRationalDivisorProduct
import EValuesFactorization.PowerSeriesGaugeRadius

/-! Prefix majorants for coefficient recurrences with finitely many rational small divisors. -/

noncomputable section

open Finset Filter
open scoped Topology NNReal ENNReal PowerSeries

namespace EValuesFactorization

/-- The (i+1) denominator factor, with a neutral factor at resonance. -/
def padicRationalDivisorFactor (p : ℕ) [Fact p.Prime] (a : ℚ) (i : ℕ) : ℝ :=
  if ((i + 1 : ℕ) : ℚ) = a then 1 else ‖((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p])‖⁻¹

theorem one_le_padicRationalDivisorFactor (p : ℕ) [Fact p.Prime] (a : ℚ)
    (hDen : ¬ p ∣ a.den) (i : ℕ) :
    1 ≤ padicRationalDivisorFactor p a i := by
  unfold padicRationalDivisorFactor
  split_ifs with h
  · exact le_rfl
  have hRat : (((i + 1 : ℕ) : ℚ) - a) ≠ 0 := sub_ne_zero.mpr h
  have hCast : ((((i + 1 : ℕ) : ℚ) - a : ℚ) : ℚ_[p]) =
      ((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p]) := by push_cast; rfl
  rw [← hCast]
  apply (one_le_inv₀ (norm_pos_iff.mpr (by exact_mod_cast hRat))).mpr
  rw [hCast]
  have hNat : ‖((i + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using (padicNormE.norm_int_le_one (p := p) (↑(i + 1 : ℕ)))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hNat (by simpa only [norm_neg] using padicNormE.norm_rat_le_one hDen))

theorem prod_range_padicRationalDivisorFactor (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ) :
    (∏ i ∈ range n, padicRationalDivisorFactor p a i) = padicRationalDivisorProduct p a n := by
  rw [padicRationalDivisorProduct, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : ((i + 1 : ℕ) : ℚ) = a
  · simp [padicRationalDivisorFactor, h]
  · simp [padicRationalDivisorFactor, h]

/-- A prefix recurrence with weights at least one, beginning after any finite
initial segment, is controlled by the product of those weights. -/
theorem exists_mul_prod_range_bound_of_prefix_bound (b w : ℕ → ℝ)
    (hw : ∀ i, 1 ≤ w i) (N : ℕ)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) → b (n + 1) ≤ w n * c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, b n ≤ C * ∏ i ∈ range n, w i := by
  let P (n : ℕ) := ∏ i ∈ range n, w i
  have hP0 (n : ℕ) : 0 ≤ P n :=
    Finset.prod_nonneg fun i _ => zero_le_one.trans (hw i)
  have hP : Monotone P := monotone_nat_of_le_succ fun i => by
    rw [show P (i + 1) = P i * w i from Finset.prod_range_succ _ _]
    exact le_mul_of_one_le_right (hP0 i) (hw i)
  have hP1 (n : ℕ) : 1 ≤ P n := (by simp [P] : (1 : ℝ) ≤ P 0).trans (hP (Nat.zero_le n))
  let t := range (N + 1)
  have ht : t.Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  let C := max 0 (t.sup' ht b)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun n => ?_⟩
  change b n ≤ C * P n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' b (show n ∈ t from mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hC (hP1 n)))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      calc
        b (i + 1) ≤ w i * (C * P i) := by
          apply hStep i (by omega)
          intro j hj
          exact (ih j (Nat.lt_succ_of_le hj)).trans (mul_le_mul_of_nonneg_left (hP hj) hC)
        _ = C * P (i + 1) := by
          rw [show P (i + 1) = P i * w i from Finset.prod_range_succ _ _]
          ring

/-- A fixed scale per recurrence step multiplies the factorial growth rate.
The finite initial segment is absorbed into the prefactor. -/
theorem exists_padicRationalDivisorRecurrence_scaled_bound (p : ℕ) [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (a : ι → ℚ) (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den)
    (L : ℝ) (hL : 1 ≤ L) (b : ℕ → ℝ) (N : ℕ)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
      b (n + 1) ≤ (L * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, b n ≤ C * ((n : ℝ) + 1) ^ s.card *
      (L * ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ s.card) ^ n := by
  let Q (n : ℕ) := ∏ k ∈ s, padicRationalDivisorFactor p (a k) n
  let w (n : ℕ) := L * Q n
  have hw (n : ℕ) : 1 ≤ w n := by
    apply one_le_mul_of_one_le_of_one_le hL
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun k hk => one_le_padicRationalDivisorFactor p (a k) (hDen k hk) n) :
          (∏ _k ∈ s, (1 : ℝ)) ≤ Q n)
  obtain ⟨C, hC, hBound⟩ := exists_mul_prod_range_bound_of_prefix_bound b w hw N hStep
  let H (k : ι) : ℕ := (((a k).den : ℤ) - (a k).num).natAbs + (a k).den + 1
  let R : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))
  refine ⟨C * (∏ k ∈ s, (H k : ℝ)), mul_nonneg hC (Finset.prod_nonneg fun k _ => by positivity), ?_⟩
  intro n
  calc
    b n ≤ C * ∏ i ∈ range n, w i := hBound n
    _ = (C * L ^ n) * ∏ k ∈ s, padicRationalDivisorProduct p (a k) n := by
      simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Q,
        Finset.prod_comm (s := range n) (t := s), prod_range_padicRationalDivisorFactor, mul_assoc]
    _ ≤ (C * L ^ n) * ∏ k ∈ s, (H k : ℝ) * ((n : ℝ) + 1) * R ^ n := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg (zero_le_one.trans hL) _))
      apply Finset.prod_le_prod
      · intro k _
        exact Finset.prod_nonneg fun i _ => inv_nonneg.mpr (norm_nonneg _)
      · intro k hk
        exact padicRationalDivisorProduct_le p (a k) (hDen k hk) n
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
      rw [← pow_mul, Nat.mul_comm n s.card, pow_mul]
      ring

/-- Each rational exponent contributes one factorial rate, counted with
multiplicity. All initial or resonant indices may be absorbed into the constant. -/
theorem exists_padicRationalDivisorRecurrence_bound (p : ℕ) [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (a : ι → ℚ) (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den)
    (b : ℕ → ℝ) (N : ℕ)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
      b (n + 1) ≤ (∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, b n ≤ C * ((n : ℝ) + 1) ^ s.card *
      (((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ s.card) ^ n := by
  simpa only [one_mul] using
    exists_padicRationalDivisorRecurrence_scaled_bound p s a hDen 1 le_rfl b N (by simpa using hStep)

/-- Polynomial growth times a fixed exponential gives the reciprocal exponential
rate as a lower bound for the ordinary radius. -/
theorem le_powerSeriesRadius_of_polynomial_exponential_bound {K : Type*}
    [NontriviallyNormedField K] (f : K⟦X⟧) (c : ℝ) {R : ℝ≥0} (hR : 0 < R)
    (d : ℕ) (hBound : ∀ n : ℕ, ‖PowerSeries.coeff K n f‖ ≤
      c * ((n : ℝ) + 1) ^ d * (R : ℝ) ^ n) :
    ((R⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius f := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr' : r < R⁻¹ := ENNReal.coe_lt_coe.mp hr
  have hRR : (0 : ℝ) < R := hR
  have hq : (R : ℝ) * (r : ℝ) < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hRR, one_div]
    exact_mod_cast hr'
  have hq₀ : 0 ≤ (R : ℝ) * (r : ℝ) := by positivity
  let q : ℝ := (R : ℝ) * (r : ℝ)
  have hT : Tendsto (fun n : ℕ => c * ((n : ℝ) + 1) ^ d * q ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one d hq₀ hq).comp
      (tendsto_add_atTop_nat 1)
    have h' := h.const_mul (c / q)
    by_cases hqne : q = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [hqne, zero_pow hn.ne']
    · convert h' using 1
      · ext n
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp
        ring
      · simp
  unfold powerSeriesRadius
  change (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n f)).radius
  apply FormalMultilinearSeries.le_radius_of_eventually_le _ 1
  filter_upwards [hT.eventually_lt_const zero_lt_one] with n hn
  rw [FormalMultilinearSeries.ofScalars_norm]
  calc
    _ ≤ (c * ((n : ℝ) + 1) ^ d * (R : ℝ) ^ n) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (hBound n) (by positivity)
    _ = c * ((n : ℝ) + 1) ^ d * q ^ n := by rw [mul_assoc, ← mul_pow]
    _ ≤ 1 := hn.le

/-- A fixed scale per recurrence step divides the uniform factorial
lower bound on the ordinary radius. -/
theorem factorial_div_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence
    (p : ℕ) [Fact p.Prime] {ι J : Type*} [Fintype J] {K : Type*}
    [NontriviallyNormedField K] (s : Finset ι) (a : ι → ℚ)
    (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den) (Y : Matrix J J K⟦X⟧)
    (L : ℝ≥0) (hL : 1 ≤ L) (b : ℕ → ℝ) (N : ℕ)
    (hNorm : ∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖ ≤ b n)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
      b (n + 1) ≤ ((L : ℝ) * ∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) :
    (padicFactorialRadius p : ℝ≥0∞) ^ s.card / (L : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨C, _, hC⟩ := exists_padicRationalDivisorRecurrence_scaled_bound p s a hDen L hLR b N hStep
  let ρ := padicFactorialRadius p
  have hρ : 0 < ρ := padicFactorialRadius_pos p
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hReal : ((ρ⁻¹ : ℝ≥0) : ℝ) = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
    rw [NNReal.coe_inv]
    simp only [ρ, padicFactorialRadius, NNReal.coe_rpow, NNReal.coe_natCast,
      Real.rpow_neg hp, inv_inv]
  let R : ℝ≥0 := L * (ρ⁻¹) ^ s.card
  have hR : 0 < R := mul_pos hL₀ (pow_pos (inv_pos.mpr hρ) _)
  have hRadius (i j : J) : ((R⁻¹ : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius (Y i j) := by
    apply le_powerSeriesRadius_of_polynomial_exponential_bound _ C hR s.card
    intro n
    rw [show R = L * (ρ⁻¹) ^ s.card from rfl, NNReal.coe_mul, NNReal.coe_pow, hReal]
    exact (hNorm n i j).trans (hC n)
  have hInv : R⁻¹ = ρ ^ s.card / L := by
    rw [show R = L * (ρ⁻¹) ^ s.card from rfl, mul_inv_rev, ← inv_pow, inv_inv, div_eq_mul_inv]
  refine le_iInf fun i => le_iInf fun j => ?_
  simpa only [hInv, ENNReal.coe_div hL₀.ne', ENNReal.coe_pow] using hRadius i j

/-- A finite family of p-integral rational denominators gives a uniform lower
bound depending only on the prime and the cardinality of the family. -/
theorem factorial_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence
    (p : ℕ) [Fact p.Prime] {ι J : Type*} [Fintype J] {K : Type*}
    [NontriviallyNormedField K] (s : Finset ι) (a : ι → ℚ)
    (hDen : ∀ k ∈ s, ¬ p ∣ (a k).den) (Y : Matrix J J K⟦X⟧)
    (b : ℕ → ℝ) (N : ℕ)
    (hNorm : ∀ n i j, ‖PowerSeries.coeff K n (Y i j)‖ ≤ b n)
    (hStep : ∀ n, N ≤ n → ∀ c : ℝ, (∀ j ≤ n, b j ≤ c) →
      b (n + 1) ≤ (∏ k ∈ s, padicRationalDivisorFactor p (a k) n) * c) :
    (padicFactorialRadius p : ℝ≥0∞) ^ s.card ≤ matrixPowerSeriesRadius Y := by
  simpa only [ENNReal.coe_one, div_one] using
    factorial_div_le_matrixPowerSeriesRadius_of_padicRationalDivisorRecurrence
      p s a hDen Y 1 le_rfl b N hNorm (by simpa only [NNReal.coe_one, one_mul] using hStep)

end EValuesFactorization
