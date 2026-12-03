import EValuesFactorization.NumberFieldGenericPrefixDefect

/-! From common connection denominator prefixes to the number-field Bombieri budget. -/

noncomputable section

open Filter NumberField Polynomial StrictEUnit
open scoped Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private theorem sum_primePrefixDenominatorCost_le (N D : ℕ) :
    (∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N,
      (D.factorization (finitePlaceRationalPrime v) : ℝ) * Real.log (finitePlaceRationalPrime v : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (D : ℝ) := by
  classical
  let fiber := numberFieldPrimeFiber K
  let f (p : ℕ) := (D.factorization p : ℝ) * Real.log (p : ℝ)
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hFiber (p : ℕ) (v : FinitePlace K) (hv : v ∈ fiber p) : finitePlaceRationalPrime v = p :=
    (mem_numberFieldPrimeFiber_iff p v).mp hv
  have hDisjoint : (↑(rationalPrimesUpTo N) : Set ℕ).PairwiseDisjoint fiber := by
    refine fun p _ q _ hpq => Finset.disjoint_left.mpr fun v hp hq => ?_
    exact hpq ((hFiber p v hp).symm.trans (hFiber q v hq))
  have hSupport : (∑ p ∈ rationalPrimesUpTo N, f p) ≤ Real.log (D : ℝ) := by
    rw [Real.log_nat_eq_sum_factorization]
    calc
      _ = ∑ p ∈ (rationalPrimesUpTo N).filter (· ∈ D.primeFactors), f p := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ D.primeFactors
        · rw [if_pos hp]
        · have hz : D.factorization p = 0 := Finsupp.not_mem_support_iff.mp (by simpa using hp)
          simp [hp, f, hz]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun p _ _ => hf p)
  unfold finitePlacesUpTo
  rw [Finset.sum_biUnion hDisjoint]
  calc
    _ ≤ ∑ p ∈ rationalPrimesUpTo N, (Module.finrank ℚ K : ℝ) * f p := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hSum : (∑ v ∈ fiber p, f (finitePlaceRationalPrime v)) = ((fiber p).card : ℝ) * f p := by
        calc
          _ = ∑ _v ∈ fiber p, f p := Finset.sum_congr rfl fun v hv => congrArg f (hFiber p v hv)
          _ = _ := by simp
      rw [hSum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast numberFieldPrimeFiber_card_le_finrank K p) (hf p)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSupport (Nat.cast_nonneg _)

private theorem sum_numberFieldConnectionDefect_le_of_prefixDenominator
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (bad : Finset (FinitePlace K)) (hGood : ∀ v ∉ bad, gaussNNNorm 1 (finitePlacePolynomial v T) = 1)
    {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hIntegral : ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
      ((D : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)) :
    (∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N, numberFieldConnectionDefect T U v) ≤
      (Module.finrank ℚ K : ℝ) * (Real.log (D : ℝ) / N) +
        (2 * (Module.finrank ℚ K : ℝ) * Real.log 16 + ∑ v ∈ bad, numberFieldConnectionDefect T U v) := by
  classical
  let s := finitePlacesUpTo (numberFieldPrimeFiber K) N
  let W := (Module.finrank ℚ K : ℝ)
  let defect := numberFieldConnectionDefect T U
  let f (v : FinitePlace K) := (D.factorization (finitePlaceRationalPrime v) : ℝ) *
    Real.log (finitePlaceRationalPrime v : ℝ)
  let g (v : FinitePlace K) := dworkRobbaPrimeLogCorrection (finitePlaceRationalPrime v) N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hPoint (v : FinitePlace K) (hv : v ∈ s) : (N : ℝ) * defect v ≤
      f v + 2 * g v + if v ∈ bad then (N : ℝ) * defect v else 0 := by
    by_cases h : v ∈ bad
    · rw [if_pos h]
      exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
        (mul_nonneg zero_le_two (dworkRobbaPrimeLogCorrection_nonneg _ _)))
    · obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
      have hpN' : finitePlaceRationalPrime v ≤ N := by
        rw [(mem_numberFieldPrimeFiber_iff p v).mp hv]
        exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
      simpa only [if_neg h, add_zero, defect, f, g] using
        mul_numberFieldConnectionDefect_le_of_prefixDenominator T hT U v (hGood v h) hpN' hD hIntegral
  have hS := Finset.sum_le_sum hPoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Finset.mul_sum] at hS
  have hF : (∑ v ∈ s, f v) ≤ W * Real.log (D : ℝ) := sum_primePrefixDenominatorCost_le (K := K) N D
  have hG : (∑ v ∈ s, g v) ≤ W * ((N : ℝ) * Real.log 16) := by
    simpa only [one_mul, s, g, W] using
      sum_place_dworkRobbaPrimeLogCorrection_le (numberFieldPrimeFiber K) finitePlaceRationalPrime
        (fun p v hv => (mem_numberFieldPrimeFiber_iff p v).mp hv) (fun _ => 1)
        (Module.finrank ℚ K : ℝ) (Nat.cast_nonneg _) (fun p => by
          simpa using (Nat.cast_le.mpr (numberFieldPrimeFiber_card_le_finrank K p) :
            ((numberFieldPrimeFiber K p).card : ℝ) ≤ (Module.finrank ℚ K : ℝ))) N
  have hBad : (∑ v ∈ s.filter (· ∈ bad), defect v) ≤ ∑ v ∈ bad, defect v :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hv => (Finset.mem_filter.mp hv).2)
      (fun _ _ _ => radiusDefect_nonneg 1 _)
  apply le_of_mul_le_mul_left _ hNR
  calc
    _ ≤ (∑ v ∈ s, f v) + 2 * (∑ v ∈ s, g v) + (N : ℝ) * (∑ v ∈ s.filter (· ∈ bad), defect v) := hS
    _ ≤ W * Real.log (D : ℝ) + 2 * (W * ((N : ℝ) * Real.log 16)) +
        (N : ℝ) * (∑ v ∈ bad, defect v) :=
      add_le_add (add_le_add hF (mul_le_mul_of_nonneg_left hG zero_le_two))
        (mul_le_mul_of_nonneg_left hBad hNR.le)
    _ = _ := by
      change _ = (N : ℝ) * (W * (Real.log (D : ℝ) / N) + (2 * W * Real.log 16 + ∑ v ∈ bad, defect v))
      field_simp [hNR.ne']
      ring

/-- Common Galochkin denominators for the actual cleared connection give
the corresponding strict or broad Bombieri budget. -/
theorem numberFieldConnectionDefectBudget_of_galochkin
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (D : ℕ → ℕ) (hD : ∀ n, 0 < D n)
    (hIntegral : ∀ N n, n ≤ N → ∀ i j k, IsIntegral ℤ
      ((D N : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)) :
    let budget (N : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N,
      numberFieldConnectionDefect T U v
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ n, (D n : ℝ) ≤ B ^ (n + 1)) → ∃ B, ∀ n, budget n ≤ B) ∧
      (((fun n => Real.log (D n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) →
        budget =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  obtain ⟨bad, hBad⟩ := exists_finitePlace_gaussNorm_eq_one T hT
  let W := (Module.finrank ℚ K : ℝ)
  let C := 2 * W * Real.log 16 + ∑ v ∈ bad, numberFieldConnectionDefect T U v
  let budget (N : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N, numberFieldConnectionDefect T U v
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    (Finset.sum_nonneg fun _ _ => radiusDefect_nonneg 1 _)
  have hNonneg (N : ℕ) : 0 ≤ budget N := Finset.sum_nonneg fun _ _ => radiusDefect_nonneg 1 _
  have hB (N : ℕ) (hN : 0 < N) : budget N ≤ W * (Real.log (D N : ℝ) / N) + C :=
    sum_numberFieldConnectionDefect_le_of_prefixDenominator T hT U bad hBad hN (hD N) (hIntegral N)
  change ((∃ B : ℝ, 1 ≤ B ∧ ∀ n, (D n : ℝ) ≤ B ^ (n + 1)) → ∃ B, ∀ n, budget n ≤ B) ∧ _
  constructor
  · rintro ⟨B, hB₀, hBN⟩
    refine ⟨W * (2 * Real.log B) + C, fun n => ?_⟩
    by_cases hn : n = 0
    · subst n
      have hEmpty : rationalPrimesUpTo 0 = ∅ := by
        ext p
        simp only [rationalPrimesUpTo, Finset.mem_filter, Finset.mem_range, Finset.not_mem_empty, iff_false]
        rintro ⟨hp, hPrime⟩
        have := hPrime.two_le
        omega
      have hz : budget 0 = 0 := by simp [budget, finitePlacesUpTo, hEmpty]
      rw [hz]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Real.log_nonneg hB₀))) hC
    · have hLog := Real.log_le_log (by exact_mod_cast hD n : (0 : ℝ) < D n) (hBN n)
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hLog
      have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hQuot : Real.log (D n : ℝ) / n ≤ 2 * Real.log B := by
        apply (div_le_iff₀ hnR).mpr
        calc
          _ ≤ ((n : ℝ) + 1) * Real.log B := hLog
          _ ≤ (2 * (n : ℝ)) * Real.log B := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hB₀)
          _ = _ := by ring
      exact (hB n (Nat.pos_of_ne_zero hn)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hQuot (Nat.cast_nonneg _)) C)
  · intro hSmall
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let η := ε / (2 * (W + 1))
    have hη : 0 < η := by dsimp [η, W]; positivity
    have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Asymptotics.isLittleO_iff.mp hSmall hη, eventually_gt_atTop (0 : ℕ),
      (tendsto_atTop.mp (hLog.const_mul_atTop (half_pos hε))) C] with n hn hn₀ hc
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hLogN := Real.log_natCast_nonneg n
    have hLogD := Real.log_natCast_nonneg (D n)
    rw [Real.norm_of_nonneg hLogD, Real.norm_of_nonneg (mul_nonneg hnR.le hLogN)] at hn
    rw [Real.norm_of_nonneg (hNonneg n), Real.norm_of_nonneg hLogN]
    have hQuot : Real.log (D n : ℝ) / n ≤ η * Real.log (n : ℝ) :=
      (div_le_iff₀ hnR).mpr (hn.trans_eq (by ring))
    have hW : W * η ≤ ε / 2 := by
      have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1) : W ≤ W + 1) hη.le
      have hη' : (W + 1) * η = ε / 2 := by
        have hNe : W + 1 ≠ 0 := by dsimp [W]; positivity
        dsimp only [η]
        field_simp [hNe]
        ring
      exact h.trans_eq hη'
    calc
      budget n ≤ W * (Real.log (D n : ℝ) / n) + C := hB n hn₀
      _ ≤ W * (η * Real.log (n : ℝ)) + (ε / 2) * Real.log (n : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hQuot (Nat.cast_nonneg _)) hc
      _ ≤ _ := by
        rw [← mul_assoc]
        calc
          _ ≤ (ε / 2) * Real.log (n : ℝ) + (ε / 2) * Real.log (n : ℝ) :=
            add_le_add_right (mul_le_mul_of_nonneg_right hW hLogN) _
          _ = _ := by ring

end EValuesFactorization
