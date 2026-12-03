import EValuesFactorization.BorelReciprocalZeroPhase
import EValuesFactorization.BorelReflectionConnectionArithmetic
import EValuesFactorization.BorelReciprocalPhaseIndicial

/-! The exact signed reciprocal operator has a regular zero phase and rational phase roots. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

local notation "F" => RatFunc K
local notation "e" => (algebraMap K[X] F)

omit [NumberField K] in
private theorem borelReflect_invol (P : K[X]) : borelReflect (borelReflect P) = P := by
  change (P.comp (-X)).comp (-X) = P
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

omit [NumberField K] in
private theorem reflectedCompanion_clearing (n : ℕ) (c : Fin (n + 1) → F)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, e (U i j) = e T * minimalDerivativeCompanion (n + 1) c i j) :
    let T₁ := borelReflect T
    let U₁ := borelReflectedConnectionNumerator U
    let c₁ (j : Fin (n + 1)) := e (U₁ (Fin.last n) j) / e T₁
    T₁ ≠ 0 ∧ ∀ i j, e (U₁ i j) = e T₁ * minimalDerivativeCompanion (n + 1) c₁ i j := by
  let T₁ := borelReflect T
  let U₁ := borelReflectedConnectionNumerator U
  let c₁ (j : Fin (n + 1)) := e (U₁ (Fin.last n) j) / e T₁
  have hT₁ : T₁ ≠ 0 := by
    intro h
    have h' := congrArg borelReflect h
    change borelReflect (borelReflect T) = borelReflect 0 at h'
    rw [borelReflect_invol T, map_zero] at h'
    exact hT h'
  have hRatT₁ : e T₁ ≠ 0 := by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hT₁
  refine ⟨hT₁, fun i j => ?_⟩
  cases i using Fin.lastCases with
  | last =>
    simp only [minimalDerivativeCompanion, Fin.val_last, lt_self_iff_false, if_false, c₁]
    change e (U₁ (Fin.last n) j) = e T₁ * (e (U₁ (Fin.last n) j) / e T₁)
    rw [mul_div, mul_comm (e T₁), mul_div_cancel_right₀ _ hRatT₁]
  | cast i =>
    have hGuard : i.val + 1 < n + 1 := by have := i.isLt; omega
    have hRow := cleared_companion_shift_row n c T U hClear i j
    change e (-C ((-1 : K) ^ i.val * (-1 : K) ^ j.val) * borelReflect (U i.castSucc j)) = _
    rw [hRow]
    simp only [minimalDerivativeCompanion, Fin.coe_castSucc, if_pos hGuard]
    by_cases hj : j = i.succ
    · subst j
      have hSign : -C ((-1 : K) ^ i.val * (-1 : K) ^ (i.val + 1)) = (1 : K[X]) := by
        rw [pow_succ (-1 : K), ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [Fin.val_succ, Pi.single_eq_same, hSign, one_mul, if_pos rfl, mul_one]
    · have hJ : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
      rw [Pi.single_eq_of_ne hj, map_zero, mul_zero, map_zero, if_neg hJ, mul_zero]

omit [NumberField K] in
private theorem reflectedCompanion_scalarTuple (n : ℕ) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) :
    sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) (borelReflect T) (borelReflectedConnectionNumerator U) =
      fun i => C ((-1 : K) ^ (n + 1)) * ordinaryReflectionTuple (n + 1)
        (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U) i := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    have hSq : (-1 : K) ^ (n + 1) * (-1 : K) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    simp only [sameCompanionScalarTuple, ordinaryReflectionTuple, Fin.lastCases_last, Fin.val_last]
    change borelReflect T = C ((-1 : K) ^ (n + 1)) * (borelReflect T * C ((-1 : K) ^ (n + 1)))
    rw [mul_comm (borelReflect T), ← mul_assoc, ← C_mul, hSq, map_one, one_mul]
  | cast j =>
    have hLast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    simp only [sameCompanionScalarTuple, ordinaryReflectionTuple, Fin.lastCases_castSucc, Fin.coe_castSucc,
      hLast, borelReflectedConnectionNumerator, Fin.val_last]
    change -(-C ((-1 : K) ^ n * (-1 : K) ^ j.val) * borelReflect (U (Fin.last n) j)) =
      C ((-1 : K) ^ (n + 1)) * (borelReflect (-U (Fin.last n) j) * C ((-1 : K) ^ j.val))
    rw [map_neg (borelReflect), pow_succ (-1 : K), mul_neg_one, C_neg, C_mul]
    ring

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The sign-reflected, gauged reciprocal polynomial tuple used by the
actual Fourier operator has its zero-phase Fuchs and rationality inputs. -/
theorem borelCompanion_reciprocalPhase_at_zero (n : ℕ) (c : Fin (n + 1) → F)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, e (U i j) = e T * minimalDerivativeCompanion (n + 1) c i j)
    (hTInt : ∀ l, IsIntegral ℤ (T.coeff l)) (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let r := n + 1
    let p := sameCompanionScalarTuple r (Nat.succ_pos n) T U
    let b := borelReciprocalPhaseTuple r p 0
    let m := (b (Fin.last r)).natTrailingDegree
    let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
    b (Fin.last r) ≠ 0 ∧ ReciprocalRegularSingularBounds r b ∧ J.natDegree = m ∧
      ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x := by
  let r := n + 1
  let T₁ := borelReflect T
  let U₁ := borelReflectedConnectionNumerator U
  let c₁ (j : Fin r) := e (U₁ (Fin.last n) j) / e T₁
  let p := sameCompanionScalarTuple r (Nat.succ_pos n) T U
  let p₁ := sameCompanionScalarTuple r (Nat.succ_pos n) T₁ U₁
  let p' := ordinaryReflectionTuple r p
  let b := borelReciprocalPhaseTuple r p 0
  let m := (b (Fin.last r)).natTrailingDegree
  let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
  let ε₀ := (-1 : K) ^ r
  let b₁ (j : Fin (r + 1)) := reciprocalSourcePolynomial r (reciprocalCommonDegree r p₁) p₁ j.val
  let m₁ := (b₁ (Fin.last r)).natTrailingDegree
  let J₁ := inverseFourierPhaseIndicial r m₁ (borelLocalFaceCoefficients r b₁)
  obtain ⟨hT₁, hClear₁⟩ := reflectedCompanion_clearing n c T U hT hClear
  have hArithmetic₁ := hasSubfactorialConnectionDenominators_borelReflect T U hArithmetic
  have hT₁Int (l : ℕ) : IsIntegral ℤ (T₁.coeff l) := by
    change IsIntegral ℤ ((borelReflect T).coeff l)
    rw [borelReflect_coeff]
    exact (hTInt l).mul (isIntegral_one.neg.pow l)
  obtain ⟨hTop₁, hReg₁, hDegree₁, hRat₁⟩ :=
    borelCompanion_rawReciprocalPhase_at_zero n c₁ T₁ U₁ hT₁ hClear₁ hT₁Int hArithmetic₁
  have hP₁ : p₁ = fun j => C ε₀ * p' j := reflectedCompanion_scalarTuple n T U
  have hε₀ : ε₀ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hDegree : reciprocalCommonDegree r p₁ = reciprocalCommonDegree r p' := by
    rw [hP₁]
    simp only [reciprocalCommonDegree, natDegree_C_mul hε₀]
  have hB : b₁ = fun j => C ε₀ * b j := by
    funext j
    change reciprocalSourcePolynomial r (reciprocalCommonDegree r p₁) p₁ j.val =
      C ε₀ * (reciprocalSourcePolynomial r (reciprocalCommonDegree r p') p' j.val).comp (X + C 0)
    rw [map_zero, add_zero, comp_X, hDegree, hP₁]
    simp only [reciprocalSourcePolynomial, reflect_C_mul, mul_assoc, Finset.mul_sum]
  have hTop : b (Fin.last r) ≠ 0 := by
    intro h
    apply hTop₁
    change b₁ (Fin.last r) = 0
    rw [hB]
    change C ε₀ * b (Fin.last r) = 0
    rw [h, mul_zero]
  have hM : m₁ = m := by
    change (b₁ (Fin.last r)).natTrailingDegree = (b (Fin.last r)).natTrailingDegree
    rw [hB]
    simp only [natTrailingDegree_mul (C_ne_zero.mpr hε₀) hTop, natTrailingDegree_C, zero_add]
  have hJ : J₁ = C ε₀ * J := by
    change inverseFourierPhaseIndicial r m₁ (borelLocalFaceCoefficients r b₁) = _
    rw [hM]
    apply inverseFourierPhaseIndicial_scale
    intro j hj
    have hM' : (C ε₀ * b (Fin.last r)).natTrailingDegree = m := by
      change (b₁ (Fin.last r)).natTrailingDegree = m at hM
      rw [hB] at hM
      exact hM
    simp only [borelLocalFaceCoefficients, show (b₁ (Fin.last r)).natTrailingDegree = m from hM,
      show (b (Fin.last r)).natTrailingDegree = m from rfl, if_pos hj, hB, coeff_C_mul, hM']
  change ReciprocalRegularSingularBounds r b₁ at hReg₁
  rw [hB] at hReg₁
  have hReg := reciprocalRegularSingularBounds_of_common_factor r b (C ε₀) (C_ne_zero.mpr hε₀) hTop hReg₁
  refine ⟨hTop, hReg, ?_, ?_⟩
  · have hD : J₁.natDegree = m₁ := hDegree₁
    rw [hJ, natDegree_C_mul hε₀, hM] at hD
    exact hD
  · intro x hx
    change J.eval x = 0 at hx
    apply hRat₁ x
    change J₁.eval x = 0
    rw [hJ, eval_mul, hx, mul_zero]

end EValuesFactorization
