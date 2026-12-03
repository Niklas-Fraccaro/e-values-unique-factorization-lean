import EValuesFactorization.BorelFiniteResidueArithmetic
import EValuesFactorization.BorelFourierPhaseIndicial

/-! Rational phase exponents derived from the exact selected Borel companion. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- The first Euler face of a local scalar tuple, taking negative indices as zero. -/
def borelLocalFaceCoefficients (r : ℕ) (p : Fin (r + 1) → K[X]) : Fin (r + 1) → K :=
  fun j => if r ≤ (p (Fin.last r)).natTrailingDegree + j.val then
    (p j).coeff ((p (Fin.last r)).natTrailingDegree + j.val - r)
  else 0

omit [NumberField K] [NumberField L] in
theorem borelLocalIndicial_eval_companion
    (n : ℕ) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0) (x : K) :
    let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
    (borelLocalIndicial (n + 1) (borelLocalFaceCoefficients (n + 1) p)).eval x =
      T.coeff T.natTrailingDegree * (regularResidueIndicial n (T.coeff T.natTrailingDegree)
        (polynomialCompanionFace n 1 1 T U)).eval x := by
  let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
  let c := borelLocalFaceCoefficients (n + 1) p
  let t := T.natTrailingDegree
  let τ := T.coeff t
  let β := polynomialCompanionFace n 1 1 T U
  have hτ : τ ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hT
  have hTop : c (Fin.last (n + 1)) = τ := by
    simp only [c, p, borelLocalFaceCoefficients, sameCompanionScalarTuple, Fin.lastCases_last, Fin.val_last]
    simp only [if_pos (by omega : n + 1 ≤ T.natTrailingDegree + (n + 1)), Nat.add_sub_cancel]
    rfl
  have hLow (j : Fin (n + 1)) : c j.castSucc = -β j := by
    have hIdx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    simp only [c, p, borelLocalFaceCoefficients, sameCompanionScalarTuple, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.coe_castSucc, hIdx, coeff_neg, β, polynomialCompanionFace,
      Nat.mul_one, Nat.one_mul, Polynomial.expand_one]
    have hj₁ : j.val ≤ n := by have := j.isLt; omega
    by_cases hj : n + 1 ≤ T.natTrailingDegree + j.val
    · rw [if_pos hj, if_pos (by omega : n + 1 - j.val ≤ T.natTrailingDegree)]
      rw [show T.natTrailingDegree + j.val - (n + 1) = T.natTrailingDegree - (n + 1 - j.val) by omega]
    · rw [if_neg hj, if_neg (by omega : ¬ n + 1 - j.val ≤ T.natTrailingDegree), neg_zero]
  change (borelLocalIndicial (n + 1) c).eval x = τ * (regularResidueIndicial n τ β).eval x
  rw [borelLocalIndicial, Fin.sum_univ_castSucc, eval_add, eval_finset_sum, regularResidueIndicial,
    eval_sub, eval_finset_sum, mul_sub, Finset.mul_sum]
  simp only [eval_mul, eval_C, hTop, hLow, Fin.val_last, Fin.coe_castSucc, neg_mul, Finset.sum_neg_distrib]
  have hScaled (j : Fin (n + 1)) : τ * (β j / τ * (descPochhammer K j.val).eval x) =
      β j * (descPochhammer K j.val).eval x := by field_simp [hτ]
  simp only [hScaled]
  ring

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- Each finite point of the exact selected Borel companion gives an
inverse Fourier phase symbol of the expected degree and with rational roots. -/
theorem borelCompanion_phaseIndicial_atFinitePoint (f : K →+* L) (a : L) (n : ℕ)
    (c : Fin (n + 1) → RatFunc K) (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let p := fun i => borelAtFinitePoint f a (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i)
    let m := (p (Fin.last (n + 1))).natTrailingDegree
    let J := inverseFourierPhaseIndicial (n + 1) m (borelLocalFaceCoefficients (n + 1) p)
    J.natDegree = m ∧ ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : L) = x := by
  let e := borelAtFinitePoint f a
  let T' := e T
  let U' := U.map e
  let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T' U'
  let m := T'.natTrailingDegree
  let C := borelLocalFaceCoefficients (n + 1) p
  let J := inverseFourierPhaseIndicial (n + 1) m C
  have hp : (fun i => e (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i)) = p :=
    funext (sameCompanionScalarTuple_mapRingHom e n T U)
  have hLeading : e (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U (Fin.last (n + 1))) = T' := by
    simp only [sameCompanionScalarTuple, Fin.lastCases_last, T']
  dsimp only
  rw [hp, hLeading]
  change J.natDegree = m ∧ ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : L) = x
  obtain ⟨c', hT', hClear', hArithmetic'⟩ := borelCompanion_atFinitePoint_clearing f a n c T U hT hClear hArithmetic
  have hTop : C (Fin.last (n + 1)) = T'.coeff m := by
    simp only [C, p, borelLocalFaceCoefficients, sameCompanionScalarTuple, Fin.lastCases_last, Fin.val_last]
    simp only [if_pos (by omega : n + 1 ≤ T'.natTrailingDegree + (n + 1)), Nat.add_sub_cancel]
    rfl
  have hRegular (j : Fin (n + 1)) (hj : U' (Fin.last n) j ≠ 0) :
      m + j.val ≤ (U' (Fin.last n) j).natTrailingDegree + (n + 1) := by
    have h := hArithmetic'.reciprocalRegularSingularBounds n c' T' U' hT' hClear'
    have hIdx : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    have hNonzero : p j.castSucc ≠ 0 := by
      simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, hIdx, neg_ne_zero] using hj
    simpa only [p, m, sameCompanionScalarTuple, Fin.lastCases_castSucc, Fin.lastCases_last,
      hIdx, natTrailingDegree_neg, Fin.coe_castSucc] using h j.castSucc hNonzero
  have hSource (x : L) (hx : (borelLocalIndicial (n + 1) C).eval x = 0) : ∃ q : ℚ, (q : L) = x := by
    rw [borelLocalIndicial_eval_companion n T' U' hT' x] at hx
    exact borelRegularResidueIndicial_rational_roots n c' T' U' hT' hClear' hRegular hArithmetic' x
      ((mul_eq_zero.mp hx).resolve_left (coeff_natTrailingDegree_ne_zero.mpr hT'))
  refine ⟨inverseFourierPhaseIndicial_natDegree _ _ _ (by rw [hTop]; exact coeff_natTrailingDegree_ne_zero.mpr hT'), ?_⟩
  apply inverseFourierPhaseIndicial_rational_roots C (fun j hj => ?_) hSource
  have hGuard : ¬ n + 1 ≤ T'.natTrailingDegree + j.val := not_le_of_gt hj
  simp only [C, p, borelLocalFaceCoefficients, sameCompanionScalarTuple, Fin.lastCases_last, if_neg hGuard]

end EValuesFactorization
