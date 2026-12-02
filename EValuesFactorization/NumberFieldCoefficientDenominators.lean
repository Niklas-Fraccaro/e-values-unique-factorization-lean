import EValuesFactorization.NumberFieldBombieriGalochkin

/-! Integer denominators from finite-place bounds on number-field coefficients. -/

noncomputable section

open Filter NumberField
open scoped Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- In the normalized completion the logarithmic norm of a natural number
is its rational prime factorization cost with the opposite sign. -/
theorem log_norm_finitePlacePadicEmbedding_natCast (v : FinitePlace K) {d : ℕ} (hd : 0 < d) :
    Real.log ‖finitePlacePadicEmbedding v (d : K)‖ =
      -(d.factorization (finitePlaceRationalPrime v) : ℝ) *
        Real.log (finitePlaceRationalPrime v : ℝ) := by
  let p := finitePlaceRationalPrime v
  rw [norm_finitePlacePadicEmbedding, finitePlacePadicAbsoluteValue_natCast,
    Padic.norm_eq_zpow_neg_valuation (p := p) (Nat.cast_ne_zero.mpr hd.ne'),
    Padic.valuation_natCast, padicValNat_def hd,
    Nat.multiplicity_eq_factorization (finitePlaceRationalPrime_prime v) hd.ne', Real.log_zpow]
  simp [p]

private theorem affine_cutoff_tendsto {A : ℕ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => A * (n + 1)) atTop atTop := by
  refine tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun n hn => hn.trans ?_
  exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hA)

private theorem affine_cutoff_mul_log_isBigO {A : ℕ} (hA : 0 < A) :
    (fun n : ℕ => ((A * (n + 1) : ℕ) : ℝ) * Real.log (↑(A * (n + 1) : ℕ) : ℝ))
      =O[atTop] fun n => (n : ℝ) * Real.log (n : ℝ) := by
  let B : ℝ := 2 * (A : ℝ)
  let c := Real.log B / Real.log 2
  have hB : 1 ≤ B := by
    have h : 1 ≤ (A : ℝ) := by exact_mod_cast hA
    dsimp [B]
    linarith
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg hB) (Real.log_natCast_nonneg 2)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Asymptotics.IsBigO.of_bound (B * (1 + c))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  let N := A * (n + 1)
  have hN₀ : 0 < (N : ℝ) := by
    exact_mod_cast Nat.mul_pos hA (Nat.succ_pos n)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn₂
  have hN : (N : ℝ) ≤ B * (n : ℝ) := by
    have hn' : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    calc
      (N : ℝ) = (A : ℝ) * ((n : ℝ) + 1) := by simp [N]
      _ ≤ (A : ℝ) * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _)
      _ = B * (n : ℝ) := by dsimp [B]; ring
  have hLn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn₂
  have hLog : Real.log (N : ℝ) ≤ (1 + c) * Real.log (n : ℝ) := by
    have hLB : Real.log B ≤ c * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hLn hc
      rwa [show c * Real.log 2 = Real.log B from div_mul_cancel₀ _ h₂.ne'] at h
    calc
      _ ≤ Real.log (B * (n : ℝ)) := Real.log_le_log hN₀ hN
      _ = Real.log B + Real.log (n : ℝ) := Real.log_mul (zero_lt_one.trans_le hB).ne' hn₀.ne'
      _ ≤ _ := by linarith
  change ‖(N : ℝ) * Real.log (N : ℝ)‖ ≤ (B * (1 + c)) * ‖(n : ℝ) * Real.log (n : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)),
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))]
  calc
    _ ≤ (B * (n : ℝ)) * ((1 + c) * Real.log (n : ℝ)) :=
      mul_le_mul hN hLog (Real.log_natCast_nonneg N) (mul_nonneg (zero_le_one.trans hB) hn₀.le)
    _ = _ := by ring

private theorem norm_le_exp_of_factorization_cover (v : FinitePlace K) {d : ℕ} (hd : 0 < d)
    (a : K) (s : ℝ) (ha : ‖finitePlacePadicEmbedding v a‖ ≤ Real.exp s)
    (hCover : s ≤ (d.factorization (finitePlaceRationalPrime v) : ℝ) *
      Real.log (finitePlaceRationalPrime v : ℝ)) :
    ‖finitePlacePadicEmbedding v ((d : K) * a)‖ ≤ 1 := by
  let p := finitePlaceRationalPrime v
  have hD₀ : 0 < ‖finitePlacePadicEmbedding v (d : K)‖ :=
    norm_pos_iff.mpr fun h => (Nat.cast_ne_zero.mpr hd.ne')
      ((finitePlacePadicEmbedding v).injective (h.trans (map_zero _).symm))
  have hD : ‖finitePlacePadicEmbedding v (d : K)‖ =
      Real.exp (-(d.factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [← log_norm_finitePlacePadicEmbedding_natCast v hd, Real.exp_log hD₀]
  rw [map_mul, norm_mul, hD]
  calc
    _ ≤ Real.exp (-(d.factorization p : ℝ) * Real.log (p : ℝ)) * Real.exp s :=
      mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
    _ = Real.exp (-(d.factorization p : ℝ) * Real.log (p : ℝ) + s) :=
      (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

set_option maxHeartbeats 1500000 in
/-- Local coefficient estimates through an affine prime cutoff give common
integer denominators. A bounded defect budget gives exponential growth,
and a sublogarithmic budget gives every positive factorial power bound. -/
theorem numberField_coefficient_denominator_of_local_bounds {ι : Type*}
    (a : ℕ → ι → K) (exceptional : Finset (FinitePlace K))
    (defect : FinitePlace K → ℝ) (hDefect : ∀ v, 0 ≤ defect v)
    (A : ℕ) (hA : 0 < A) (γ κ : ℝ) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ)
    (hGood : ∀ n v, v ∉ exceptional → finitePlaceRationalPrime v ≤ A * (n + 1) →
      ∀ m ≤ n, ∀ i, ‖finitePlacePadicEmbedding v (a m i)‖ ≤
        Real.exp (γ * (n + 1 : ℝ) * defect v +
          κ * ((1 + (Nat.log (finitePlaceRationalPrime v) (A * (n + 1)) : ℝ)) *
            Real.log (finitePlaceRationalPrime v : ℝ))))
    (hOutside : ∀ n v, v ∉ exceptional → A * (n + 1) < finitePlaceRationalPrime v →
      ∀ m ≤ n, ∀ i, ‖finitePlacePadicEmbedding v (a m i)‖ ≤ 1)
    (hBad : ∀ v ∈ exceptional, ∃ B : ℝ, 0 ≤ B ∧
      ∀ n m, m ≤ n → ∀ i, ‖finitePlacePadicEmbedding v (a m i)‖ ≤ Real.exp ((n + 1 : ℝ) * B)) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n, defect v
    ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧
      (∀ n m, m ≤ n → ∀ i, IsIntegral ℤ ((d n : K) * a m i)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (d n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  classical
  let fiber := numberFieldPrimeFiber K
  let p := finitePlaceRationalPrime (K := K)
  let cutoff (n : ℕ) := A * (n + 1)
  have hFiber (q : ℕ) (v : FinitePlace K) (hv : v ∈ fiber q) : p v = q :=
    (mem_numberFieldPrimeFiber_iff q v).mp hv
  have hPrime (v : FinitePlace K) : (p v).Prime := finitePlaceRationalPrime_prime v
  choose rate hRate using hBad
  let badRate (v : FinitePlace K) : ℝ := if h : v ∈ exceptional then rate v h else 0
  let cost (N : ℕ) (v : FinitePlace K) :=
    if v ∈ exceptional then (N : ℝ) * badRate v
    else if p v ≤ N then (N : ℝ) * (γ * defect v) +
      (2 * κ) * dworkRobbaPrimeLogCorrection (p v) N else 0
  let q := roundedPlaceDenominator fiber p exceptional cost
  let d (n : ℕ) := q (cutoff n)
  have hCost (N : ℕ) (v : FinitePlace K) : 0 ≤ cost N v := by
    unfold cost
    split_ifs with hv h
    · exact mul_nonneg (Nat.cast_nonneg _) (by simpa only [badRate, dif_pos hv] using (hRate v hv).1)
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hγ (hDefect v)))
        (mul_nonneg (mul_nonneg zero_le_two hκ) (dworkRobbaPrimeLogCorrection_nonneg _ _))
    · exact le_rfl
  have hVanish (N : ℕ) (v : FinitePlace K) (hv : v ∉ finitePlacesUpTo fiber N ∪ exceptional) :
      cost N v = 0 := by
    have hBadPlace : v ∉ exceptional := fun h => hv (Finset.mem_union_right _ h)
    have hLarge : ¬p v ≤ N := by
      intro h
      apply hv
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p v,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), hPrime v⟩,
        (mem_numberFieldPrimeFiber_iff _ _).mpr rfl⟩
    simp [cost, hBadPlace, hLarge]
  have hPos (n : ℕ) : 0 < d n :=
    roundedPlaceDenominator_pos fiber p exceptional cost (fun v _ => hPrime v) (cutoff n)
  have hWeight (s : ℕ) : (∑ _ ∈ fiber s, (1 : ℝ)) ≤ (Module.finrank ℚ K : ℝ) := by
    simpa using (Nat.cast_le.mpr (numberFieldPrimeFiber_card_le_finrank K s) : ((fiber s).card : ℝ) ≤ _)
  have hGrowth := roundedPlaceDenominator_growth_of_dworkRobba fiber p exceptional cost hFiber
    (fun v _ => hPrime v) (fun _ => 1) (Module.finrank ℚ K : ℝ) (Nat.cast_nonneg _) hWeight
    (2 * κ) (mul_nonneg zero_le_two hκ) badRate (fun v => γ * defect v)
    hCost (fun v => mul_nonneg hγ (hDefect v)) (fun _ => zero_le_one)
    (fun N v hv => by
      by_cases hl : p v ≤ N
      · simp [cost, hv, hl]
      · simpa only [cost, if_neg hv, if_neg hl, one_mul] using
          add_nonneg (mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hγ (hDefect v)))
            (mul_nonneg (mul_nonneg zero_le_two hκ) (dworkRobbaPrimeLogCorrection_nonneg (p v) N)))
    (fun N v hv => by simp [cost, hv])
  have hLocal (n : ℕ) (v : FinitePlace K) (m : ℕ) (hm : m ≤ n) (i : ι) :
      ‖finitePlacePadicEmbedding v (a m i)‖ ≤ Real.exp (cost (cutoff n) v) := by
    have hN : (n + 1 : ℝ) ≤ (cutoff n : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (n + 1) hA
    by_cases hv : v ∈ exceptional
    · simp only [cost, if_pos hv, badRate, dif_pos hv]
      exact ((hRate v hv).2 n m hm i).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hN (hRate v hv).1))
    by_cases hl : p v ≤ cutoff n
    · refine (hGood n v hv hl m hm i).trans (Real.exp_le_exp.mpr ?_)
      have hLog : (1 : ℝ) ≤ Nat.log (p v) (cutoff n) := by
        exact_mod_cast Nat.log_pos (hPrime v).one_lt hl
      have hCorr : (1 + (Nat.log (p v) (cutoff n) : ℝ)) * Real.log (p v : ℝ) ≤
          2 * dworkRobbaPrimeLogCorrection (p v) (cutoff n) := by
        rw [dworkRobbaPrimeLogCorrection, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_natCast_nonneg _)
      have hLinear := mul_le_mul_of_nonneg_right hN (mul_nonneg hγ (hDefect v))
      simp only [cost, if_neg hv, if_pos hl]
      change γ * (n + 1 : ℝ) * defect v +
          κ * ((1 + (Nat.log (p v) (cutoff n) : ℝ)) * Real.log (p v : ℝ)) ≤ _
      calc
        _ ≤ (cutoff n : ℝ) * (γ * defect v) +
            κ * (2 * dworkRobbaPrimeLogCorrection (p v) (cutoff n)) := by
          rw [mul_comm γ, mul_assoc]
          exact add_le_add hLinear (mul_le_mul_of_nonneg_left hCorr hκ)
        _ = _ := by ring
    · simpa only [cost, if_neg hv, if_neg hl, Real.exp_zero] using
        hOutside n v hv (lt_of_not_ge hl) m hm i
  change ∃ d : ℕ → ℕ, _
  refine ⟨d, hPos, ?_, ?_, ?_⟩
  · intro n m hm i
    apply (isIntegral_iff_finitePlace_le_one _).mpr
    intro v
    apply (norm_finitePlacePadicEmbedding_le_one_iff v _).mp
    exact norm_le_exp_of_factorization_cover v (hPos n) _ _ (hLocal n v m hm i)
      (localCost_le_roundedPlaceDenominator_factorization_of_vanishing fiber p exceptional
        cost hFiber hPrime hCost hVanish (cutoff n) v)
  · rintro ⟨B, hB⟩
    obtain ⟨E, hE, hSeq⟩ := hGrowth.1
      ⟨γ * B, fun N => by
        change (∑ v ∈ finitePlacesUpTo fiber N, γ * defect v) ≤ γ * B
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hB N) hγ⟩
    refine ⟨E ^ A, one_le_pow₀ hE, fun n => ?_⟩
    rw [← pow_mul]
    exact hSeq (cutoff n)
  · intro hBudget
    have hWeighted := hBudget.const_mul_left γ
    have hSeq := hGrowth.2 (by simpa only [Finset.mul_sum] using hWeighted)
    have hLog := (hSeq.comp_tendsto (affine_cutoff_tendsto hA)).trans_isBigO
      (affine_cutoff_mul_log_isBigO hA)
    exact ⟨hLog, fun ε hε => denominator_le_factorial_rpow_of_littleO d hPos hLog hε⟩

end EValuesFactorization
