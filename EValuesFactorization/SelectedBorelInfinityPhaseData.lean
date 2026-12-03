import EValuesFactorization.AlgebraicBorelReciprocalPhase
import EValuesFactorization.BorelSignedReciprocalZeroPhase
import WideEIntegralClosed.BroadBorelSelection
import ExtendedSourceCompanion

/-! Every phase of the exact selected broad Borel source has its arithmetic Frobenius data. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE WideEIntegralClosed
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L] [NumberField K] [Algebra K L] [Algebra.IsAlgebraic K L]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- All centers of the exact signed reciprocal tuple have the Fuchs and
rational indicial data over the whole algebraic constant field. -/
theorem borelCompanion_algebraicReciprocalPhase (a : L) (n : ℕ) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hTInt : ∀ l, IsIntegral ℤ (T.coeff l))
    (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    BorelReciprocalPhaseFaceData (n + 1)
      (fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map (algebraMap K L)) a := by
  refine borelReciprocalPhaseFaceData_of_finiteSubfields (n + 1)
    (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U) a ?_
  intro F _ a' _
  by_cases ha' : a' = 0
  · subst a'
    let e := algebraMap K F
    let T' := T.map e
    let U' := U.map (Polynomial.mapRingHom e)
    let c' := extendedSourceCompanion e n T U
    have hT' : T' ≠ 0 := (Polynomial.map_ne_zero_iff e.injective).mpr hT
    have hClear' : ∀ i j, algebraMap F[X] (RatFunc F) (U' i j) = algebraMap F[X] (RatFunc F) T' *
        minimalDerivativeCompanion (n + 1) c' i j := extendedSourceCompanion_clearing e n c T U hT hClear
    have hTInt' (l : ℕ) : IsIntegral ℤ (T'.coeff l) := by
      change IsIntegral ℤ ((T.map e).coeff l)
      rw [coeff_map]
      exact map_isIntegral_int e (hTInt l)
    have hArithmetic' : HasSubfactorialConnectionDenominators T' U' :=
      hasSubfactorialConnectionDenominators_mapCoeff e T U hArithmetic
    have hTuple : (fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map e) =
        sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T' U' :=
      funext (sameCompanionScalarTuple_field_map e (n + 1) (Nat.succ_pos n) T U)
    change BorelReciprocalPhaseFaceData (n + 1)
      (fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map e) 0
    rw [hTuple]
    exact borelCompanion_reciprocalPhase_at_zero n c' T' U' hT' hClear' hTInt' hArithmetic'
  · exact borelCompanion_reciprocalPhase_at_ne_zero (algebraMap K F) a' ha' n c T U hT hClear hArithmetic

/-- This applies to the actual `source` retained by the origin Frobenius
construction, with its original number-field companion and clearing. -/
theorem broadBorelCompanion_source_phaseData {f : ℂ → ℂ} {a : ℕ → WideE.AlgebraicComplex}
    (C : BroadBorelCompanion a) (expansion : WideE.HasFactorialExpansion f a) (b : WideE.AlgebraicComplex) :
    BorelReciprocalPhaseFaceData (C.source expansion).order (C.source expansion).operator b := by
  letI : NumberField C.coefficientField := C.numberField
  letI : Algebra.IsAlgebraic C.coefficientField WideE.AlgebraicComplex :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) C.coefficientField
  have hInt (l : ℕ) : IsIntegral ℤ (C.clearingPolynomial.coeff l) := by
    rw [BroadBorelCompanion.clearingPolynomial, coeff_map]
    exact NumberField.RingOfIntegers.isIntegral_coe _
  exact borelCompanion_algebraicReciprocalPhase b C.rankMinusOne C.companionCoefficients
    C.clearingPolynomial C.clearingMatrix C.denominator_ne_zero C.clears_companion hInt C.subfactorial

end EValuesFactorization
