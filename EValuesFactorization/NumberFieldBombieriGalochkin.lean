import EValuesFactorization.BombieriGalochkinAssembly
import EValuesFactorization.GenericDworkRobbaCost
import EValuesFactorization.NumberFieldPadicCompletion

/-! Conditional Bombieri-to-Galochkin transfer for the actual finite places
and divided connection coefficients of a number-field system. -/

noncomputable section

open Filter NumberField Polynomial StrictEUnit
open scoped Asymptotics Classical NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- The clearing polynomial over a normalized finite-place completion. -/
def finitePlacePolynomial (v : FinitePlace K) (T : K[X]) :
    (FinitePlacePadicCompletion v)[X] :=
  T.map (finitePlacePadicEmbedding v)

/-- The cleared numerator matrix over a normalized finite-place completion. -/
def finitePlacePolynomialMatrix (v : FinitePlace K) (U : Matrix (Fin r) (Fin r) K[X]) :
    Matrix (Fin r) (Fin r) (FinitePlacePadicCompletion v)[X] :=
  U.map (finitePlacePolynomial v)

theorem gaussNNNorm_finitePlacePolynomial_le_one_iff (v : FinitePlace K) (P : K[X]) :
    gaussNNNorm 1 (finitePlacePolynomial v P) ≤ 1 ↔ ∀ k, v (P.coeff k) ≤ 1 := by
  have hCoeff (k : ℕ) :
      (finitePlacePolynomial v P).coeff k = finitePlacePadicEmbedding v (P.coeff k) :=
    Polynomial.coeff_map _ k
  constructor
  · intro h k
    have hNorm := (gaussNNNorm_coeff_le 1 (finitePlacePolynomial v P) k).trans h
    rw [hCoeff, one_pow, mul_one] at hNorm
    exact (norm_finitePlacePadicEmbedding_le_one_iff v (P.coeff k)).mp
      (NNReal.coe_le_coe.mpr hNorm)
  · intro h
    apply Finset.sup_le
    intro k _
    rw [hCoeff, one_pow, mul_one]
    exact NNReal.coe_le_coe.mp
      ((norm_finitePlacePadicEmbedding_le_one_iff v (P.coeff k)).mpr (h k))

/-- A fixed finite family of polynomials is integral outside finitely
many actual finite places. -/
theorem exists_finitePlace_unitGaussNorm {ι : Type*} (s : Finset ι) (P : ι → K[X]) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional, ∀ i ∈ s,
      gaussNNNorm 1 (finitePlacePolynomial v (P i)) ≤ 1 := by
  obtain ⟨exceptional, h⟩ := exists_finitePlace_exceptional_for_coefficients
    (s.sigma fun i => (P i).support) (fun u => (P u.1).coeff u.2)
  refine ⟨exceptional, fun v hv i hi => (gaussNNNorm_finitePlacePolynomial_le_one_iff v _).mpr ?_⟩
  intro k
  by_cases hk : k ∈ (P i).support
  · exact h v hv ⟨i, k⟩ (Finset.mem_sigma.mpr ⟨hi, hk⟩)
  · rw [Polynomial.not_mem_support_iff.mp hk, map_zero]
    exact zero_le_one

/-- A nonzero clearing polynomial has Gauss norm exactly one outside
finitely many actual finite places. -/
theorem exists_finitePlace_gaussNorm_eq_one (T : K[X]) (hT : T ≠ 0) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional,
      gaussNNNorm 1 (finitePlacePolynomial v T) = 1 := by
  obtain ⟨badUpper, hUpper⟩ :=
    exists_finitePlace_unitGaussNorm (Finset.univ : Finset Unit) (fun _ => T)
  have hFinite := FinitePlace.mulSupport_finite (Polynomial.leadingCoeff_ne_zero.mpr hT)
  refine ⟨badUpper ∪ hFinite.toFinset, fun v hv => ?_⟩
  have hOne : v T.leadingCoeff = 1 := by
    by_contra h
    exact hv (Finset.mem_union_right _ (hFinite.mem_toFinset.mpr h))
  have hNorm : ‖finitePlacePadicEmbedding v T.leadingCoeff‖ = 1 := by
    rw [norm_finitePlacePadicEmbedding]
    change (v T.leadingCoeff) ^ finitePlaceNormExponent v = 1
    rw [hOne, Real.one_rpow]
  have hCoeff := gaussNNNorm_coeff_le 1 (finitePlacePolynomial v T) T.natDegree
  rw [finitePlacePolynomial, Polynomial.coeff_map, Polynomial.coeff_natDegree, one_pow, mul_one] at hCoeff
  have hNNorm : ‖finitePlacePadicEmbedding v T.leadingCoeff‖₊ = 1 := NNReal.eq hNorm
  rw [hNNorm] at hCoeff
  exact le_antisymm (hUpper v (fun h => hv (Finset.mem_union_left _ h)) () (Finset.mem_univ _)) hCoeff

private theorem lt_prime_of_not_mem_numberField_cutoff (v : FinitePlace K) {n : ℕ}
    (hv : v ∉ finitePlacesUpTo (numberFieldPrimeFiber K) n) : n < finitePlaceRationalPrime v := by
  apply lt_of_not_ge
  intro hle
  have hp : finitePlaceRationalPrime v ∈ rationalPrimesUpTo n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), finitePlaceRationalPrime_prime v⟩
  have hMem := (mem_numberFieldPrimeFiber_iff (finitePlaceRationalPrime v) v).mpr rfl
  exact hv (Finset.mem_biUnion.mpr ⟨finitePlaceRationalPrime v, hp, hMem⟩)

/-- The unit-capped radius of the actual generic matrix at a finite place. -/
def numberFieldConnectionGenericRadius (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (v : FinitePlace K) : ℝ :=
  (gaussPointMatrixCappedRadius (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) 0).toReal

/-- The logarithmic generic radius defect of the actual number-field system. -/
def numberFieldConnectionDefect (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (v : FinitePlace K) : ℝ :=
  radiusDefect 1 (numberFieldConnectionGenericRadius T U v)

/-- The good-place Dwork--Robba coefficient bound needed for the transfer.
The rank is `r` and the initial constant is one. -/
def numberFieldDworkRobbaCoefficientBound (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (v : FinitePlace K) : Prop :=
  ∀ (m : ℕ) (i j : Fin r),
    ‖PowerSeries.coeff _ m (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1)
      (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) i j)‖ ≤
      (finitePlaceRationalPrime v : ℝ) ^ ((r - 1) * Nat.log (finitePlaceRationalPrime v) m) /
        numberFieldConnectionGenericRadius T U v ^ m

/-- A fixed polynomial coefficient allowance at the good places suffices
for strict and broad common denominators of the divided connection matrices. -/
theorem numberFieldGalochkinDenominator_of_dworkRobba_exponent (κ : ℕ)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (exceptional : Finset (FinitePlace K))
    (hEstimate : ∀ v ∉ exceptional, r < finitePlaceRationalPrime v →
      gaussNNNorm 1 (finitePlacePolynomial v T) = 1 →
      (∀ i j, gaussNNNorm 1 (finitePlacePolynomialMatrix v U i j) ≤ 1) →
      ∀ (m : ℕ) (i j : Fin r),
        ‖PowerSeries.coeff _ m (gaussPointFundamentalMatrix (zero_lt_one : (0 : ℝ≥0) < 1)
          (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) i j)‖ ≤
          (finitePlaceRationalPrime v : ℝ) ^ (κ * Nat.log (finitePlaceRationalPrime v) m) /
            numberFieldConnectionGenericRadius T U v ^ m) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect T U v
    ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧
      (∀ n m, m ≤ n → ∀ i j k, IsIntegral ℤ
        ((d n : K) * (dividedPolynomialConnectionSequence T U m i j).coeff k)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B ^ n) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (d n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  classical
  let family (ij : Fin r × Fin r) := U ij.1 ij.2
  obtain ⟨nonintegral, hUnit⟩ := exists_finitePlace_unitGaussNorm Finset.univ family
  let fiber := numberFieldPrimeFiber K
  obtain ⟨nonunit, hClearing⟩ := exists_finitePlace_gaussNorm_eq_one T hT
  let bad := exceptional ∪ nonintegral ∪ nonunit ∪ finitePlacesUpTo fiber r
  let prime := finitePlaceRationalPrime (K := K)
  let cost (n : ℕ) (v : FinitePlace K) :=
    dividedConnectionPrefixLogCost (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) n
  let d := roundedPlaceDenominator fiber prime bad cost
  have hGood (v : FinitePlace K) (hv : v ∉ bad) :
      v ∉ exceptional ∧ r < prime v ∧ gaussNNNorm 1 (finitePlacePolynomial v T) = 1 ∧
      (∀ i j, gaussNNNorm 1 (finitePlacePolynomialMatrix v U i j) ≤ 1) := by
    have hExcluded : v ∉ exceptional ∧ v ∉ nonintegral ∧ v ∉ nonunit ∧
        v ∉ finitePlacesUpTo fiber r := by simpa [bad, Finset.mem_union, not_or, and_assoc] using hv
    obtain ⟨he, hi, hu, hr⟩ := hExcluded
    exact ⟨he, lt_prime_of_not_mem_numberField_cutoff v hr, hClearing v hu,
      fun i j => hUnit v hi (i, j) (Finset.mem_univ _)⟩
  have hFiber (p : ℕ) (v : FinitePlace K) (hv : v ∈ fiber p) : prime v = p :=
    (mem_numberFieldPrimeFiber_iff p v).mp hv
  have hPrime (v : FinitePlace K) : (prime v).Prime := finitePlaceRationalPrime_prime v
  have hCost (n : ℕ) (v : FinitePlace K) : 0 ≤ cost n v := dividedConnectionPrefixLogCost_nonneg _ _ _
  have hPos (n : ℕ) : 0 < d n :=
    roundedPlaceDenominator_pos fiber prime bad cost (fun v _ => hPrime v) n
  have hLocal (n : ℕ) (v : FinitePlace K) (hv : v ∉ bad) :
      cost n v ≤ (n : ℝ) * numberFieldConnectionDefect T U v +
        (κ : ℝ) * (1 * dworkRobbaPrimeLogCorrection (prime v) n) := by
    obtain ⟨he, hr, hTv, hUv⟩ := hGood v hv
    have hTn : finitePlacePolynomial v T ≠ 0 := Polynomial.map_ne_zero hT
    have hRadius := gaussPointMatrixCappedRadius_toReal_pos_padic (prime v)
      (finitePlacePolynomial v T) hTn (finitePlacePolynomialMatrix v U) 0
    simpa only [one_mul] using dividedConnectionPrefixLogCost_le_of_genericDworkRobba_exponent
      (finitePlacePolynomial v T) hTn hTv.le (finitePlacePolynomialMatrix v U) (hPrime v) κ
      hRadius (hEstimate v he hr hTv hUv) n
  have hFixed (v : FinitePlace K) : ∃ B : ℝ, ∀ n, cost n v ≤ (n : ℝ) * B := by
    obtain ⟨B, _, hB⟩ := dividedConnectionPrefixLogCost_linear_padic (prime v)
      (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U)
    exact ⟨B, hB⟩
  choose badRate hBadRate using hFixed
  have hWeight (p : ℕ) : (∑ _ ∈ fiber p, (1 : ℝ)) ≤ (Module.finrank ℚ K : ℝ) := by
    simpa using (Nat.cast_le.mpr (numberFieldPrimeFiber_card_le_finrank K p) :
      ((fiber p).card : ℝ) ≤ (Module.finrank ℚ K : ℝ))
  have hGrowth := roundedPlaceDenominator_growth_of_dworkRobba fiber prime bad cost hFiber
    (fun v _ => hPrime v) (fun _ => 1) (Module.finrank ℚ K : ℝ) (Nat.cast_nonneg _) hWeight
    (κ : ℝ) (Nat.cast_nonneg _) badRate (numberFieldConnectionDefect T U) hCost
    (fun v => radiusDefect_nonneg 1 _) (fun _ => zero_le_one) hLocal (fun n v _ => hBadRate v n)
  have hVanish (n : ℕ) (v : FinitePlace K) (hv : v ∉ finitePlacesUpTo fiber n ∪ bad) : cost n v = 0 := by
    have hgt : n < prime v := lt_prime_of_not_mem_numberField_cutoff v
      (fun h => hv (Finset.mem_union_left _ h))
    obtain ⟨_, _, hTv, hUv⟩ := hGood v (fun h => hv (Finset.mem_union_right _ h))
    exact dividedConnectionPrefixLogCost_eq_zero_of_lt_prime (prime v)
      (finitePlacePolynomial v T) (finitePlacePolynomialMatrix v U) hgt hTv.le hUv
  refine ⟨d, hPos, ?_, hGrowth.1, fun h => ?_⟩
  · intro n m hm i j k
    apply (isIntegral_iff_finitePlace_le_one _).mpr
    intro v
    apply (norm_finitePlacePadicEmbedding_le_one_iff v _).mp
    have hCover := localCost_le_roundedPlaceDenominator_factorization_of_vanishing fiber prime
      bad cost hFiber hPrime hCost hVanish n v
    rw [map_mul, map_natCast, ← Polynomial.coeff_map, dividedPolynomialConnectionSequence_mapCoeff]
    exact norm_mul_dividedConnectionCoeff_le_one (prime v) (finitePlacePolynomial v T)
      (finitePlacePolynomialMatrix v U) (hPos n) hm i j k hCover
  · have hLog := hGrowth.2 h
    exact ⟨hLog, fun ε hε => denominator_le_factorial_rpow_of_littleO d hPos hLog hε⟩

/-- The strict and broad denominator transfer from the classical
rank-minus-one coefficient bound. -/
theorem numberFieldGalochkinDenominator_of_dworkRobba
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (exceptional : Finset (FinitePlace K))
    (hEstimate : ∀ v ∉ exceptional, r < finitePlaceRationalPrime v →
      gaussNNNorm 1 (finitePlacePolynomial v T) = 1 →
      (∀ i j, gaussNNNorm 1 (finitePlacePolynomialMatrix v U i j) ≤ 1) →
      numberFieldDworkRobbaCoefficientBound T U v) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect T U v
    ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧
      (∀ n m, m ≤ n → ∀ i j k, IsIntegral ℤ
        ((d n : K) * (dividedPolynomialConnectionSequence T U m i j).coeff k)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B ^ n) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (d n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) :=
  numberFieldGalochkinDenominator_of_dworkRobba_exponent (r - 1) T hT U exceptional hEstimate

end EValuesFactorization
