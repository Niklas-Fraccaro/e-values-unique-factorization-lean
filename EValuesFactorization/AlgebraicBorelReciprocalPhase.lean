import EValuesFactorization.BorelFourierNonzeroPhase
import ReciprocalArrayFieldMap
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Rational phase roots of the exact selected companion over an algebraic coefficient field. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L]

theorem borelReciprocalPhaseTuple_map (f : K →+* L) (r : ℕ) (p : Fin (r + 1) → K[X])
    (a : K) (j : Fin (r + 1)) :
    (borelReciprocalPhaseTuple r p a j).map f = borelReciprocalPhaseTuple r (fun i => (p i).map f) (f a) j := by
  have hReflect : (fun i => (ordinaryReflectionTuple r p i).map f) =
      ordinaryReflectionTuple r (fun i => (p i).map f) := funext (ordinaryReflectionTuple_field_map f r p)
  simp only [borelReciprocalPhaseTuple, map_comp, Polynomial.map_add, map_X, map_C, reciprocalSourcePolynomial_field_map]
  rw [← hReflect, reciprocalCommonDegree_field_map]

private theorem borelLocalFaceCoefficients_map (f : K →+* L) (r : ℕ) (p : Fin (r + 1) → K[X]) :
    borelLocalFaceCoefficients r (fun i => (p i).map f) = fun j => f (borelLocalFaceCoefficients r p j) := by
  funext j
  simp only [borelLocalFaceCoefficients, polynomial_natTrailingDegree_map]
  split_ifs <;> simp

private theorem inverseFourierPhaseIndicial_map (f : K →+* L) (r m : ℕ) (c : Fin (r + 1) → K) :
    (inverseFourierPhaseIndicial r m c).map f = inverseFourierPhaseIndicial r m (fun j => f (c j)) := by
  simp only [inverseFourierPhaseIndicial, Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      map_comp, descPochhammer_map, Polynomial.map_add, map_X, Polynomial.map_natCast, map_mul, map_pow,
      map_neg, map_one, map_natCast]
  · rw [Polynomial.map_zero]

/-- The exact local tuple and its phase symbol over one coefficient field. -/
def BorelReciprocalPhaseFaceData (r : ℕ) (p : Fin (r + 1) → K[X]) (a : K) : Prop :=
  let b := borelReciprocalPhaseTuple r p a
  let m := (b (Fin.last r)).natTrailingDegree
  let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
  b (Fin.last r) ≠ 0 ∧ ReciprocalRegularSingularBounds r b ∧ J.natDegree = m ∧
    ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x

section Algebraic

variable [NumberField K] [Algebra K L] [Algebra.IsAlgebraic K L]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Each root descends together with the center to a finite coefficient field,
so rationality over those fields applies to all actual phase roots. -/
theorem borelReciprocalPhaseFaceData_of_finiteSubfields (r : ℕ) (pK : Fin (r + 1) → K[X]) (a : L)
    (hFinite : ∀ (F : IntermediateField K L) [NumberField F] (a' : F), (a' : L) = a →
      BorelReciprocalPhaseFaceData r (fun i => (pK i).map (algebraMap K F)) a') :
    BorelReciprocalPhaseFaceData r (fun i => (pK i).map (algebraMap K L)) a := by
  classical
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let b := borelReciprocalPhaseTuple r (fun i => (pK i).map (algebraMap K L)) a
  let m := (b (Fin.last r)).natTrailingDegree
  let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b)
  have hLocal (x : L) : b (Fin.last r) ≠ 0 ∧ ReciprocalRegularSingularBounds r b ∧ J.natDegree = m ∧
      (J.eval x = 0 → ∃ q : ℚ, (q : L) = x) := by
    let F := IntermediateField.adjoin K ({a, x} : Set L)
    let φ : F →+* L := F.subtype
    have hφ : Function.Injective φ := Subtype.val_injective
    letI : Finite ({a, x} : Set L) := (Set.finite_singleton x).insert a
    letI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin (fun z _ =>
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
    letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    letI : FiniteDimensional ℚ F := FiniteDimensional.trans ℚ K F
    letI : NumberField F := ⟨⟩
    let a' : F := ⟨a, IntermediateField.subset_adjoin K _ (by simp)⟩
    let x' : F := ⟨x, IntermediateField.subset_adjoin K _ (by simp)⟩
    let b' := borelReciprocalPhaseTuple r (fun i => (pK i).map (algebraMap K F)) a'
    let m' := (b' (Fin.last r)).natTrailingDegree
    let J' := inverseFourierPhaseIndicial r m' (borelLocalFaceCoefficients r b')
    have hB : (fun i => (b' i).map φ) = b := by
      funext i
      change (borelReciprocalPhaseTuple r (fun j => (pK j).map (algebraMap K F)) a' i).map φ = b i
      rw [borelReciprocalPhaseTuple_map φ]
      simp only [Polynomial.map_map, b]
      rfl
    have hM : m' = m := by
      change (b' (Fin.last r)).natTrailingDegree = (b (Fin.last r)).natTrailingDegree
      rw [← hB]
      exact (polynomial_natTrailingDegree_map φ (b' (Fin.last r))).symm
    have hJ : J'.map φ = J := by
      change (inverseFourierPhaseIndicial r m' (borelLocalFaceCoefficients r b')).map φ = _
      rw [inverseFourierPhaseIndicial_map φ, ← borelLocalFaceCoefficients_map φ, hB, hM]
    obtain ⟨hTop', hReg', hDeg', hRat'⟩ := hFinite F a' rfl
    have hTop : b (Fin.last r) ≠ 0 := by
      rw [← hB]
      exact (Polynomial.map_ne_zero_iff hφ).mpr hTop'
    have hReg := reciprocalRegularSingularBounds_map φ r b' hReg'
    rw [hB] at hReg
    refine ⟨hTop, hReg, ?_, fun hZero => ?_⟩
    · rw [← hJ, natDegree_map_eq_of_injective hφ, ← hM]
      exact hDeg'
    · have hEval : φ (J'.eval x') = J.eval x := by
        rw [← hJ, ← show φ x' = x from rfl, eval_map, eval₂_at_apply]
      have hZero' : J'.eval x' = 0 := hφ (hEval.trans (hZero.trans (map_zero φ).symm))
      obtain ⟨q, hq⟩ := hRat' x' hZero'
      refine ⟨q, ?_⟩
      simpa only [map_ratCast] using congrArg φ hq
  exact ⟨(hLocal 0).1, (hLocal 0).2.1, (hLocal 0).2.2.1, fun x => (hLocal x).2.2.2⟩

/-- The selected companion supplies rational roots of the exact reciprocal
phase symbol at each nonzero center in the whole algebraic ground. -/
theorem borelCompanion_algebraicReciprocalPhase_at_ne_zero
    (a : L) (ha : a ≠ 0) (n : ℕ) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let p := fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map (algebraMap K L)
    let b := borelReciprocalPhaseTuple (n + 1) p a
    let m := (b (Fin.last (n + 1))).natTrailingDegree
    let J := inverseFourierPhaseIndicial (n + 1) m (borelLocalFaceCoefficients (n + 1) b)
    b (Fin.last (n + 1)) ≠ 0 ∧ ReciprocalRegularSingularBounds (n + 1) b ∧ J.natDegree = m ∧
      ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : L) = x := by
  refine borelReciprocalPhaseFaceData_of_finiteSubfields (n + 1)
    (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U) a ?_
  intro F _ a' heq
  have ha' : a' ≠ 0 := by
    intro h
    subst a'
    exact ha heq.symm
  exact borelCompanion_reciprocalPhase_at_ne_zero (algebraMap K F) a' ha' n c T U hT hClear hArithmetic

end Algebraic

end EValuesFactorization
