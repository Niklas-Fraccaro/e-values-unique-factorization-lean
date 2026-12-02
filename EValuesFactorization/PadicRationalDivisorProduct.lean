import EValuesFactorization.PadicShiftedPochhammer

/-! Products of small divisors for rational exponents, with resonant indices omitted. -/

noncomputable section

open Filter Finset
open scoped Topology

namespace EValuesFactorization

/-- In a coprime progression, a subset of nonzero terms has total valuation at most
the factorial valuation plus the logarithm of a bound on the absolute values. -/
theorem padicValInt_arithmetic_progression_subset_le (p : ℕ) [Fact p.Prime]
    (A : ℤ) (B n M : ℕ) (s : Finset ℕ) (hs : s ⊆ range n)
    (hB : ¬ p ∣ B) (hnM : n ≤ M)
    (hNonzero : ∀ i ∈ s, A + (B : ℤ) * (i : ℤ) ≠ 0)
    (hSize : ∀ i ∈ s, (A + (B : ℤ) * (i : ℤ)).natAbs ≤ M) :
    (∑ i ∈ s, padicValInt p (A + (B : ℤ) * (i : ℤ))) ≤
      padicValNat p n.factorial + Nat.log p M := by
  classical
  have hp : p.Prime := Fact.out
  let t := Ico 1 (Nat.log p M + 1)
  let a (i : ℕ) := A + (B : ℤ) * (i : ℤ)
  have hCount (i : ℕ) (hi : i ∈ s) :
      padicValInt p (a i) = ∑ j ∈ t, if (p ^ j : ℤ) ∣ a i then 1 else 0 := by
    have hPos : 0 < (a i).natAbs := Int.natAbs_pos.mpr (hNonzero i hi)
    have hLog : Nat.log p (a i).natAbs < Nat.log p M + 1 :=
      (Nat.log_mono_right (hSize i hi)).trans_lt (Nat.lt_succ_self _)
    have hVal := (padicValNat_eq_emultiplicity hPos).trans
      (Nat.emultiplicity_eq_card_pow_dvd hp.ne_one hPos hLog)
    have hValNat : padicValInt p (a i) = (t.filter (fun j => p ^ j ∣ (a i).natAbs)).card := by
      exact_mod_cast hVal
    rw [hValNat, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hDvd : (p ^ j : ℤ) ∣ a i ↔ p ^ j ∣ (a i).natAbs := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
    simp only [hDvd]
  have hFullCount (j : ℕ) :
      ((range n).filter (fun i => (p ^ j : ℤ) ∣ a i)).card ≤ n / p ^ j + 1 := by
    have hCoprime : B.Coprime p := (hp.coprime_iff_not_dvd.mpr hB).symm
    simpa only [a, Nat.cast_pow] using
      (card_dvd_arithmetic_progression_bounds (p ^ j) B (pow_pos hp.pos j)
        (hCoprime.pow_right j) A n).2
  have hFact :
      padicValNat p n.factorial = ∑ j ∈ t, n / p ^ j :=
    padicValNat_factorial ((Nat.log_mono_right hnM).trans_lt (Nat.lt_succ_self _))
  change (∑ i ∈ s, padicValInt p (a i)) ≤ _
  calc
    _ = ∑ i ∈ s, ∑ j ∈ t, if (p ^ j : ℤ) ∣ a i then 1 else 0 :=
      Finset.sum_congr rfl hCount
    _ = ∑ j ∈ t, ∑ i ∈ s, if (p ^ j : ℤ) ∣ a i then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ t, (s.filter (fun i => (p ^ j : ℤ) ∣ a i)).card := by
      simp only [Finset.card_filter]
    _ ≤ ∑ j ∈ t, (n / p ^ j + 1) := by
      refine Finset.sum_le_sum fun j _ => le_trans ?_ (hFullCount j)
      exact Finset.card_le_card (Finset.filter_subset_filter _ hs)
    _ = padicValNat p n.factorial + Nat.log p M := by
      rw [hFact]
      simp [t, Finset.sum_add_distrib]

/-- The product of inverse p-adic norms of the nonzero divisors (m-a), for (1 ≤ m ≤ n). -/
def padicRationalDivisorProduct (p : ℕ) [Fact p.Prime] (a : ℚ) (n : ℕ) : ℝ :=
  ∏ i ∈ (range n).filter (fun i => ((i + 1 : ℕ) : ℚ) ≠ a),
    ‖((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p])‖⁻¹

private theorem rational_divisor_eq (a : ℚ) (i : ℕ) :
    ((i + 1 : ℕ) : ℚ) - a =
      (((a.den : ℤ) - a.num + (a.den : ℤ) * (i : ℤ) : ℤ) : ℚ) / (a.den : ℚ) := by
  have hDen : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hNum : a * (a.den : ℚ) = (a.num : ℚ) := ((div_eq_iff hDen).mp a.num_div_den).symm
  apply (eq_div_iff hDen).mpr
  rw [sub_mul, hNum]
  push_cast
  ring

/-- For a rational (p)-integral exponent, omitting its possible resonance gives a
polynomial correction to the universal factorial bound. -/
theorem padicRationalDivisorProduct_le (p : ℕ) [Fact p.Prime] (a : ℚ)
    (hDen : ¬ p ∣ a.den) (n : ℕ) :
    let C := ((a.den : ℤ) - a.num).natAbs + a.den + 1
    padicRationalDivisorProduct p a n ≤ (C : ℝ) * ((n : ℝ) + 1) *
      ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ n := by
  classical
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let A : ℤ := (a.den : ℤ) - a.num
  let w (i : ℕ) := A + (a.den : ℤ) * (i : ℤ)
  let C := A.natAbs + a.den + 1
  let M := C * (n + 1)
  let s := (range n).filter (fun i => ((i + 1 : ℕ) : ℚ) ≠ a)
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hnM : n ≤ M := calc
    n ≤ n + 1 := Nat.le_succ _
    _ = 1 * (n + 1) := by rw [one_mul]
    _ ≤ M := Nat.mul_le_mul_right _ hC
  have hM : M ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _)
  have hs : s ⊆ range n := Finset.filter_subset _ _
  have hNonzero (i : ℕ) (hi : i ∈ s) : w i ≠ 0 := by
    intro hw
    have heq : (((i + 1 : ℕ) : ℚ) - a) = 0 := (rational_divisor_eq a i).trans (by
      change (w i : ℚ) / (a.den : ℚ) = 0
      simp [hw])
    exact (mem_filter.mp hi).2 (sub_eq_zero.mp heq)
  have hSize (i : ℕ) (hi : i ∈ s) : (w i).natAbs ≤ M := by
    calc
      _ ≤ A.natAbs + ((a.den : ℤ) * (i : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = A.natAbs + a.den * i := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ A.natAbs + a.den * n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp (hs hi)).le) _
      _ ≤ M := by
        dsimp only [M, C]
        nlinarith [Nat.zero_le (A.natAbs * n)]
  have hFactor (i : ℕ) (hi : i ∈ s) :
      ‖((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p])‖⁻¹ = (p : ℝ) ^ padicValInt p (w i) := by
    have hRat : (((i + 1 : ℕ) : ℚ) - a) ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hi).2
    have hCast : ((((i + 1 : ℕ) : ℚ) - a : ℚ) : ℚ_[p]) =
        ((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p]) := by push_cast; rfl
    have hNum : (w i : ℚ) ≠ 0 := by exact_mod_cast hNonzero i hi
    have hDenNe : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    rw [← hCast, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hRat),
      Padic.valuation_ratCast, rational_divisor_eq]
    change ((p : ℝ) ^ (-padicValRat p ((w i : ℚ) / (a.den : ℚ))))⁻¹ = _
    rw [padicValRat.div hNum hDenNe, padicValRat.of_int, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hDen, Nat.cast_zero, sub_zero, zpow_neg, inv_inv,
      zpow_natCast]
  have hSum := padicValInt_arithmetic_progression_subset_le p A a.den n M s hs hDen hnM
    hNonzero hSize
  have hLegendre : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    have h : (p - 1) * padicValNat p n.factorial ≤ n :=
      (sub_one_mul_padicValNat_factorial (p := p) n).trans_le (Nat.sub_le _ _)
    have hCast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, mul_comm] at hCast
    exact (le_div_iff₀ (sub_pos.mpr hpR)).mpr hCast
  change (∏ i ∈ s, ‖((i + 1 : ℕ) : ℚ_[p]) - (a : ℚ_[p])‖⁻¹) ≤ _
  calc
    _ = ∏ i ∈ s, (p : ℝ) ^ padicValInt p (w i) := Finset.prod_congr rfl hFactor
    _ = (p : ℝ) ^ (∑ i ∈ s, padicValInt p (w i)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (p : ℝ) ^ (padicValNat p n.factorial + Nat.log p M) :=
      pow_le_pow_right₀ hpR.le hSum
    _ = (p : ℝ) ^ Nat.log p M * (p : ℝ) ^ padicValNat p n.factorial := by
      rw [pow_add, mul_comm]
    _ ≤ (M : ℝ) * (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) := by
      apply mul_le_mul
      · exact_mod_cast Nat.pow_log_le_self p hM
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hpR.le hLegendre
      · positivity
      · positivity
    _ = _ := by
      change (M : ℝ) * (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) =
        (C : ℝ) * ((n : ℝ) + 1) * ((p : ℝ) ^ (1 / ((p : ℝ) - 1))) ^ n
      push_cast [M]
      rw [← Real.rpow_mul_natCast (zero_lt_one.trans hpR).le]
      congr 2
      ring

/-- Every rate strictly larger than the factorial rate eventually dominates the
product of nonresonant rational small divisors. -/
theorem eventually_padicRationalDivisorProduct_lt_pow (p : ℕ) [Fact p.Prime] (a : ℚ)
    (hDen : ¬ p ∣ a.den) {r : ℝ} (hr : (p : ℝ) ^ (1 / ((p : ℝ) - 1)) < r) :
    ∀ᶠ n : ℕ in atTop, padicRationalDivisorProduct p a n < r ^ n := by
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let C : ℕ := ((a.den : ℤ) - a.num).natAbs + a.den + 1
  let R : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) - 1))
  have hR : 0 < R := Real.rpow_pos_of_pos hpR _
  have hr0 : 0 < r := hR.trans hr
  have hq0 : 0 ≤ R / r := (div_pos hR hr0).le
  have hq1 : R / r < 1 := (div_lt_one hr0).mpr hr
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hSelf := tendsto_self_mul_const_pow_of_lt_one hq0 hq1
  have hT : Tendsto (fun n : ℕ => (C : ℝ) * ((n : ℝ) + 1) * (R / r) ^ n)
      atTop (𝓝 0) := by
    convert (hSelf.add hPow).const_mul (C : ℝ) using 1
    · ext n
      ring
    · rw [add_zero, mul_zero]
  filter_upwards [hT.eventually_lt_const zero_lt_one] with n hn
  have hBound := padicRationalDivisorProduct_le p a hDen n
  change padicRationalDivisorProduct p a n ≤ (C : ℝ) * ((n : ℝ) + 1) * R ^ n at hBound
  exact hBound.trans_lt ((div_lt_one (pow_pos hr0 n)).mp (by
    rw [mul_div_assoc, ← div_pow]
    exact hn))

/-- The upper asymptotic (n)th-root rate is at most (p^{1/(p-1)}), also for
integral exponents with one resonant divisor. -/
theorem eventually_padicRationalDivisorProduct_rpow_lt (p : ℕ) [Fact p.Prime] (a : ℚ)
    (hDen : ¬ p ∣ a.den) {r : ℝ} (hr : (p : ℝ) ^ (1 / ((p : ℝ) - 1)) < r) :
    ∀ᶠ n : ℕ in atTop, padicRationalDivisorProduct p a n ^ (1 / (n : ℝ)) < r := by
  have hp : p.Prime := Fact.out
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 := (Real.rpow_pos_of_pos hpR _).trans hr
  filter_upwards [eventually_padicRationalDivisorProduct_lt_pow p a hDen hr,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNonneg : 0 ≤ padicRationalDivisorProduct p a n :=
    Finset.prod_nonneg fun i _ => inv_nonneg.mpr (norm_nonneg _)
  calc
    _ < (r ^ n) ^ (1 / (n : ℝ)) := Real.rpow_lt_rpow hNonneg hn (one_div_pos.mpr hnR)
    _ = r := by
      rw [← Real.rpow_natCast_mul hr0.le, mul_one_div_cancel hnR.ne', Real.rpow_one]

end EValuesFactorization
