import EValuesFactorization.NumberFieldGalochkinDefectBudget
import WideE.ConnectionArithmetic
import ActualMinimalArithmeticConnection

/-! Generic radius budgets of the actual minimal ordinary Borel companions. -/

noncomputable section

open Filter NumberField Polynomial StrictEUnit
open scoped Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

/-- Choose one denominator sequence for a subfactorial Galochkin certificate.
Minimality makes the same sequence work for every exponent. -/
theorem exists_commonConnectionDenominators_with_littleO_log
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (hDen : WideE.HasSubfactorialConnectionDenominators T U) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧
      (∀ N n, n ≤ N → ∀ i j k, IsIntegral ℤ
        ((D N : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)) ∧
      ((fun n => Real.log (D n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) := by
  let valid (N d : ℕ) := 0 < d ∧ ∀ n ≤ N, ∀ i j k, IsIntegral ℤ
    ((d : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)
  have hExists (N : ℕ) : ∃ d, valid N d := by
    obtain ⟨_, _, h⟩ := hDen 1 one_pos
    obtain ⟨d, hPos, _, hInt⟩ := h N
    exact ⟨d, hPos, hInt⟩
  let D (N : ℕ) := Nat.find (hExists N)
  have hD (N : ℕ) : valid N (D N) := Nat.find_spec (hExists N)
  refine ⟨D, fun n => (hD n).1, fun N => (hD N).2, ?_⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨C, hC, hApprox⟩ := hDen (ε / 2) (half_pos hε)
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_atTop.mp (hLog.const_mul_atTop (half_pos hε))) (Real.log C)] with n hn hCLog
  obtain ⟨d, hd, hdB, hdInt⟩ := hApprox n
  have hdLe : D n ≤ d := Nat.find_min' (hExists n) (show valid n d from ⟨hd, hdInt⟩)
  have hDLog := Real.log_le_log (by exact_mod_cast (hD n).1 : (0 : ℝ) < D n)
    ((show (D n : ℝ) ≤ d by exact_mod_cast hdLe).trans hdB)
  have hFact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (Real.rpow_pos_of_pos hFact _).ne', Real.log_rpow hFact] at hDLog
  have hFactLog : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hFact (by exact_mod_cast Nat.factorial_le_pow n)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnLog := Real.log_natCast_nonneg n
  have hCLog' : Real.log C ≤ (ε / 2) * ((n : ℝ) * Real.log (n : ℝ)) := hCLog.trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hnLog hnR) (half_pos hε).le)
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hnLog)]
  exact (hDLog.trans (add_le_add hCLog' (mul_le_mul_of_nonneg_left hFactLog (half_pos hε).le))).trans_eq (by ring)

/-- The strict arithmetic of the original E-coefficients bounds the sum of
generic defects of their actual minimal Borel companion. -/
theorem exists_boundedBorelDefectBudget_of_strictArithmetic
    (F : IntermediateField ℚ AlgebraicComplex) [NumberField F]
    (a : ℕ → AlgebraicComplex) (ha : HasStrictEArithmetic a) (hmem : ∀ n, a n ∈ F)
    (hr : 0 < r) (c : Fin r → RatFunc F)
    (hCyclic : OrdinaryBorelMinimalCyclicData
      (HahnSeries.ofPowerSeries ℤ F (PowerSeries.mk (ordinaryBorelFieldCoefficient F a hmem))) r c) :
    ∃ (T : F[X]) (U : Matrix (Fin r) (Fin r) F[X]), T ≠ 0 ∧
      (∀ i j, algebraMap F[X] (RatFunc F) (U i j) =
        algebraMap F[X] (RatFunc F) T * minimalDerivativeCompanion r c i j) ∧
      ∃ B, ∀ N, (∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) N, numberFieldConnectionDefect T U v) ≤ B := by
  obtain ⟨_, T, UI, hT, hClear, B, hB, hDen⟩ :=
    ordinaryBorelMinimalCyclic_arithmetic_connection F a ha hmem r hr c hCyclic
  choose D hD hSize hIntegral using hDen
  exact ⟨_, _, hT, hClear,
    (numberFieldConnectionDefectBudget_of_galochkin _ hT _ D hD hIntegral).1 ⟨B, hB, hSize⟩⟩

/-- The broad arithmetic of the original E-coefficients gives the
sublogarithmic generic budget of their actual minimal Borel companion. -/
theorem exists_littleOBorelDefectBudget_of_wideArithmetic
    (F : IntermediateField ℚ AlgebraicComplex) [NumberField F]
    (a : ℕ → AlgebraicComplex) (ha : WideE.HasWideEArithmetic a) (hmem : ∀ n, a n ∈ F)
    (hr : 0 < r) (c : Fin r → RatFunc F)
    (hCyclic : OrdinaryBorelMinimalCyclicData
      (HahnSeries.ofPowerSeries ℤ F (PowerSeries.mk (ordinaryBorelFieldCoefficient F a hmem))) r c) :
    ∃ (T : F[X]) (U : Matrix (Fin r) (Fin r) F[X]), T ≠ 0 ∧
      (∀ i j, algebraMap F[X] (RatFunc F) (U i j) =
        algebraMap F[X] (RatFunc F) T * minimalDerivativeCompanion r c i j) ∧
      (fun N => ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) N, numberFieldConnectionDefect T U v) =o[atTop]
        fun N => Real.log (N : ℝ) := by
  let A := minimalDerivativeCompanion r c
  obtain ⟨_, _, _, _, _, _, T, UI, _, _, _, hT, hClear⟩ := exists_integral_polynomial_matrix_clearing F r A
  let G := PowerSeries.mk (ordinaryBorelFieldCoefficient F a hmem)
  let U : Matrix (Fin r) (Fin r) F[X] := Matrix.of fun i j => (UI i j).map (algebraMap (𝓞 F) F)
  obtain ⟨hIndep, hSystem⟩ := minimal_companion_powerSeries_clearing G r c hCyclic
    (T.map (algebraMap (𝓞 F) F)) U hClear
  have hPrefix := WideE.ordinaryBorel_hasSubfactorialIntegralPrefixes F a ha hmem r
  have hDen := WideE.hasSubfactorialConnectionDenominators_of_integralPrefixes hr T U A
    (ordinaryDerivativePrefix r G) hT hClear hIndep hSystem hPrefix
  obtain ⟨D, hD, hIntegral, hSmall⟩ := exists_commonConnectionDenominators_with_littleO_log _ U hDen
  exact ⟨_, U, hT, hClear,
    (numberFieldConnectionDefectBudget_of_galochkin _ hT U D hD hIntegral).2 hSmall⟩

end EValuesFactorization
