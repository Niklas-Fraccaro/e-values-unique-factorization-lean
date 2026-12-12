import EValuesFactorization.BorelOriginalBudget
import EValuesFactorization.BorelCompanionFieldExtension
import EValuesFactorization.NumberFieldBorelDefectBudget
import EValuesFactorization.NumberFieldLaurentBorelRadius

/-! Radius bounds for factorial Laurent series. -/

noncomputable section

open Filter HahnSeries NumberField Polynomial StrictEUnit WideE WideEIntegralClosed
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex

/-- The literal number-field Laurent series of an entire factorial expansion
divided by the indicated power of the argument. -/
def factorialPoleLaurentSeries {K : Type*} [Field K] (a : ℕ → K) (m : ℕ) : LaurentSeries K :=
  single (-(m : ℤ)) 1 * ofPowerSeries ℤ K (PowerSeries.mk fun n => a n / (n.factorial : K))

private theorem finitePlace_factorialPole_radius {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (a : ℕ → K) (m : ℕ) :
    let e := finitePlacePadicEmbedding v
    let p := finitePlaceRationalPrime v
    powerSeriesRadius (laurentPowerTail (laurentSeriesMap e (factorialPoleLaurentSeries a m)) 0) =
      (padicFactorialRadius p : ℝ≥0∞) * powerSeriesRadius
        (laurentPowerTail (laurentSeriesMap e (ofPowerSeries ℤ K (PowerSeries.mk a))) 0) := by
  intro e p
  let L := FinitePlacePadicCompletion v
  letI : Fact p.Prime := ⟨finitePlaceRationalPrime_prime v⟩
  unfold factorialPoleLaurentSeries
  rw [map_mul, laurentSeriesMap_single, map_one, powerSeriesRadius_laurentPowerTail_shift,
    laurentSeriesMap_ofPowerSeries, laurentSeriesMap_ofPowerSeries]
  change (FormalMultilinearSeries.ofScalars L (fun n =>
    PowerSeries.coeff L n (laurentPowerTail (ofPowerSeries ℤ L (PowerSeries.map e
      (PowerSeries.mk fun k => a k / (k.factorial : K)))) 0))).radius =
    (padicFactorialRadius p : ℝ≥0∞) * (FormalMultilinearSeries.ofScalars L (fun n =>
      PowerSeries.coeff L n (laurentPowerTail (ofPowerSeries ℤ L (PowerSeries.map e (PowerSeries.mk a))) 0))).radius
  have hCoeff (g : ℕ → K) (n : ℕ) :
      PowerSeries.coeff L n (laurentPowerTail (ofPowerSeries ℤ L (PowerSeries.map e (PowerSeries.mk g))) 0) =
        e (g n) := by
    rw [laurentPowerTail, PowerSeries.coeff_mk, zero_add, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp_rw [hCoeff, map_div₀, map_natCast]
  simpa only [mul_comm] using radius_factorial_normalization_padic p L (fun k => e (a k))

private theorem finitePlace_factorialPole_defect {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (a : ℕ → K) (m : ℕ) :
    let e := finitePlacePadicEmbedding v
    fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v))
      (powerSeriesRadius (laurentPowerTail (laurentSeriesMap e (factorialPoleLaurentSeries a m)) 0)) =
    fourierOrdinaryRadiusDefect 1
      (powerSeriesRadius (laurentPowerTail (laurentSeriesMap e (ofPowerSeries ℤ K (PowerSeries.mk a))) 0)) := by
  intro e
  let p := finitePlaceRationalPrime v
  letI : Fact p.Prime := ⟨finitePlaceRationalPrime_prime v⟩
  rw [finitePlace_factorialPole_radius]
  unfold fourierOrdinaryRadiusDefect cappedFourierOrdinaryRadius
  rw [mul_comm (padicFactorialRadius p : ℝ≥0∞), ENNReal.mul_div_cancel_right
    (ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne') ENNReal.coe_ne_top, ENNReal.coe_one, div_one]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The radius budget for a literal factorial Laurent expansion holds over
any number field containing the field of a selected Borel companion. -/
theorem LaurentNumeratorBudget_of_BorelCompanion {a : ℕ → κ}
    (C : BroadBorelCompanion a) (F : IntermediateField ℚ κ) [NumberField F]
    (hF : C.coefficientField ≤ F) (ha : HasWideEArithmetic a) (m : ℕ) :
    let aF := ordinaryBorelFieldCoefficient F a (fun k => hF (C.coefficients_mem k))
    let R (v : FinitePlace F) := powerSeriesRadius
      (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v) (factorialPoleLaurentSeries aF m)) 0)
    let b (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
      fourierOrdinaryRadiusDefect (padicFactorialRadius (finitePlaceRationalPrime v)) (R v)
    (∀ v, 0 < R v) ∧ (HasStrictEArithmetic a → ∃ B, ∀ q, b q ≤ B) ∧
      b =o[atTop] fun n => Real.log (n : ℝ) := by
  intro aF R b
  let hm (k : ℕ) := hF (C.coefficients_mem k)
  let G := PowerSeries.mk aF
  obtain ⟨n, c, hCyc⟩ := BroadBorelCompanion.exists_minimalCyclic_of_le C F hF
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc F) := minimalDerivativeCompanion (n + 1) c
  obtain ⟨_, _, _, _, _, _, T₀, U₀, _, _, _, hT, hClear⟩ := exists_integral_polynomial_matrix_clearing F (n + 1) A
  let τ := algebraMap (𝓞 F) F
  let T := T₀.map τ
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) F[X] := Matrix.of fun i j => (U₀ i j).map τ
  obtain ⟨hIndep, hSystem⟩ := minimal_companion_powerSeries_clearing G (n + 1) c hCyc T U hClear
  have hPrefix := ordinaryBorel_hasSubfactorialIntegralPrefixes F a ha hm (n + 1)
  have hArithmetic := hasSubfactorialConnectionDenominators_of_integralPrefixes (Nat.succ_pos n) T₀ U A
    (ordinaryDerivativePrefix (n + 1) G) hT hClear hIndep hSystem hPrefix
  obtain ⟨hPos, hStrictComp, hWideComp⟩ := ordinaryBorelDefectBudget_of_minimalCompanion
    (ofPowerSeries ℤ F G) c hCyc T U hT hClear hArithmetic
  have hEq (q : ℕ) : b q = ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q,
      fourierOrdinaryRadiusDefect 1 (powerSeriesRadius (laurentPowerTail
        (laurentSeriesMap (finitePlacePadicEmbedding v) (ofPowerSeries ℤ F G)) 0)) :=
    Finset.sum_congr rfl fun v _ => finitePlace_factorialPole_defect v aF m
  have hR v : 0 < R v := by
    letI : Fact (finitePlaceRationalPrime v).Prime := ⟨finitePlaceRationalPrime_prime v⟩
    change 0 < powerSeriesRadius (laurentPowerTail
      (laurentSeriesMap (finitePlacePadicEmbedding v) (factorialPoleLaurentSeries aF m)) 0)
    rw [finitePlace_factorialPole_radius v]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos _).ne') (hPos v).ne'
  refine ⟨hR, fun hs => ?_, ?_⟩
  · obtain ⟨T', U', hT', hClear', hGeneric⟩ :=
      exists_boundedBorelDefectBudget_of_strictArithmetic F a hs hm (Nat.succ_pos n) c hCyc
    have hG (q : ℕ) : (∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q, numberFieldConnectionDefect T U v) =
        ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber F) q, numberFieldConnectionDefect T' U' v :=
      Finset.sum_congr rfl fun v _ => numberFieldConnectionDefect_eq_same_rational_matrix A T T' hT hT' U U' hClear hClear' v
    have hStrict := hStrictComp (by simpa only [hG] using hGeneric)
    simpa only [← hEq] using hStrict
  · obtain ⟨D, hD, hInt, hSmall⟩ := exists_commonConnectionDenominators_with_littleO_log T U hArithmetic
    have hWide := hWideComp ((numberFieldConnectionDefectBudget_of_galochkin T hT U D hD hInt).2 hSmall)
    simpa only [← hEq] using hWide

end EValuesFactorization
