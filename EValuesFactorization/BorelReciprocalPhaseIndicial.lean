import EValuesFactorization.BorelFinitePhaseIndicial
import EValuesFactorization.BorelReciprocalFiniteRegularity
import OrdinaryReflectionValuation

/-! Phase faces of the sign-reflected, gauged reciprocal Borel source. -/

noncomputable section

open Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L]

private theorem ordinaryReflectionTuple_comp_add (r : ℕ) (p : Fin (r + 1) → K[X])
    (a : K) (j : Fin (r + 1)) :
    (ordinaryReflectionTuple r p j).comp (X + C a) =
      ordinaryReflectionTuple r (fun i => (p i).comp (X + C (-a))) j := by
  rw [ordinaryReflectionTuple, ordinaryReflectionTuple, mul_comp, C_comp, comp_assoc, comp_assoc,
    neg_comp, add_comp, X_comp, C_comp, Polynomial.C_neg, neg_add]
  rw [X_comp]

theorem inverseFourierPhaseIndicial_scale (r m : ℕ) (c c' : Fin (r + 1) → K)
    (u : K) (hu : ∀ j, r ≤ m + j.val → c' j = u * c j) :
    inverseFourierPhaseIndicial r m c' = C u * inverseFourierPhaseIndicial r m c := by
  rw [inverseFourierPhaseIndicial, inverseFourierPhaseIndicial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : r ≤ m + j.val
  · rw [if_pos hj, if_pos hj, hu j hj, ← mul_assoc (C u), ← C_mul]
    congr 2
    ring
  · rw [if_neg hj, if_neg hj, mul_zero]

private theorem reflected_first_face_sign (r m j : ℕ) (hj : r ≤ m + j) :
    (-1 : K) ^ (m + j - r + j) = (-1 : K) ^ (m + r) := by
  have hEven (n : ℕ) : (-1 : K) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  calc
    (-1 : K) ^ (m + j - r + j) = (-1 : K) ^ (m + j - r + j + (r + r)) := by
      rw [pow_add (-1 : K) (m + j - r + j) (r + r), hEven, mul_one]
    _ = (-1 : K) ^ (m + r + (j + j)) := by congr 1; omega
    _ = (-1 : K) ^ (m + r) := by rw [pow_add (-1 : K) (m + r) (j + j), hEven, mul_one]

/-- Simultaneous sign reflection of the source variable and derivative
multiplies the inverse Fourier indicial face by a common unit. -/
theorem inverseFourierPhaseIndicial_ordinaryReflection (r : ℕ) (p : Fin (r + 1) → K[X]) :
    let m := (p (Fin.last r)).natTrailingDegree
    inverseFourierPhaseIndicial r m
        (fun j => (ordinaryReflectionTuple r p j).coeff (m + j.val - r)) =
      C ((-1 : K) ^ (m + r)) * inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r p) := by
  let m := (p (Fin.last r)).natTrailingDegree
  apply inverseFourierPhaseIndicial_scale
  intro j hj
  rw [ordinaryReflectionTuple_coeff, reflected_first_face_sign r m j.val hj]
  change (p j).coeff (m + j.val - r) * (-1 : K) ^ (m + r) =
    (-1 : K) ^ (m + r) * (if r ≤ m + j.val then (p j).coeff (m + j.val - r) else 0)
  rw [if_pos hj, mul_comm]

private theorem reciprocalSource_rootMultiplicity_top (a : K) (ha : a ≠ 0) (r : ℕ)
    (q : Fin (r + 1) → K[X]) (hq : q (Fin.last r) ≠ 0) :
    (reciprocalSourcePolynomial r (reciprocalCommonDegree r q) q r).rootMultiplicity a =
      (q (Fin.last r)).rootMultiplicity a⁻¹ := by
  let d := reciprocalCommonDegree r q
  let M := Polynomial.C ((-1 : K) ^ r) * X ^ (2 * r + 1)
  have hM : M.eval a ≠ 0 := by
    simpa only [M, eval_mul, eval_C, eval_pow, eval_X] using
      mul_ne_zero (pow_ne_zero r (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))) (pow_ne_zero (2 * r + 1) ha)
  have hProd : (q (Fin.last r)).reflect d * M ≠ 0 := by
    rw [show (q (Fin.last r)).reflect d * M = reciprocalSourcePolynomial r d q r from
      (reciprocalSourcePolynomial_top r d q).symm]
    exact reciprocalSourcePolynomial_top_ne_zero r d q hq
  change (reciprocalSourcePolynomial r d q r).rootMultiplicity a = _
  rw [reciprocalSourcePolynomial_top, rootMultiplicity_mul hProd, rootMultiplicity_eq_zero hM, add_zero,
    rootMultiplicity_reflect_of_ne_zero a ha _ d (reciprocalCommonDegree_bound r q (Fin.last r))]

/-- The literal local coefficient tuple used in the inverse Fourier phase construction. -/
def borelReciprocalPhaseTuple (r : ℕ) (p : Fin (r + 1) → K[X]) (a : K) : Fin (r + 1) → K[X] :=
  let q := ordinaryReflectionTuple r p
  fun j => (reciprocalSourcePolynomial r (reciprocalCommonDegree r q) q j.val).comp (X + C a)

set_option maxHeartbeats 1500000 in
/-- At a nonzero phase, the exact reciprocal face is a nonzero scalar
multiple of the exact ordinary Borel face at `-1/a`. -/
theorem borelReciprocalPhaseTuple_face (r : ℕ) (p : Fin (r + 1) → K[X]) (a : K) (ha : a ≠ 0)
    (hTop : p (Fin.last r) ≠ 0)
    (hReg : ReciprocalRegularSingularBounds r (fun j => (p j).comp (X + C (-a⁻¹)))) :
    let p₀ (j : Fin (r + 1)) := (p j).comp (X + C (-a⁻¹))
    let b := borelReciprocalPhaseTuple r p a
    let m := (p₀ (Fin.last r)).natTrailingDegree
    b (Fin.last r) ≠ 0 ∧ ReciprocalRegularSingularBounds r b ∧
    (b (Fin.last r)).natTrailingDegree = m ∧
    ∃ u : K, u ≠ 0 ∧
      inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r b) =
        C u * inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r p₀) := by
  let p₀ (j : Fin (r + 1)) := (p j).comp (X + C (-a⁻¹))
  let q := ordinaryReflectionTuple r p
  let b := borelReciprocalPhaseTuple r p a
  let m := (p₀ (Fin.last r)).natTrailingDegree
  let d := reciprocalCommonDegree r q
  have hQTop : q (Fin.last r) ≠ 0 := (ordinaryReflectionTuple_ne_zero_iff r p _).mpr hTop
  have hReflection (j : Fin (r + 1)) : (q j).comp (X + C a⁻¹) = ordinaryReflectionTuple r p₀ j :=
    ordinaryReflectionTuple_comp_add r p a⁻¹ j
  have hMultiplicity (j : Fin (r + 1)) : (q j).rootMultiplicity a⁻¹ = (p₀ j).natTrailingDegree := by
    rw [rootMultiplicity_eq_natTrailingDegree, hReflection, ordinaryReflectionTuple_natTrailingDegree]
  have hQRegular (j : Fin (r + 1)) (hj : q j ≠ 0) :
      (q (Fin.last r)).rootMultiplicity a⁻¹ + j.val ≤ (q j).rootMultiplicity a⁻¹ + r := by
    rw [hMultiplicity, hMultiplicity]
    apply hReg
    apply comp_X_add_C_eq_zero_iff.not.mpr
    exact (ordinaryReflectionTuple_ne_zero_iff r p _).mp hj
  have hBTop : b (Fin.last r) ≠ 0 := by
    change (reciprocalSourcePolynomial r d q r |>.comp (X + C a)) ≠ 0
    exact comp_X_add_C_eq_zero_iff.not.mpr (reciprocalSourcePolynomial_top_ne_zero r d q hQTop)
  have hBMultiplicity : (b (Fin.last r)).natTrailingDegree = m := by
    change ((reciprocalSourcePolynomial r d q r).comp (X + C a)).natTrailingDegree = m
    rw [← rootMultiplicity_eq_natTrailingDegree, reciprocalSource_rootMultiplicity_top a ha r q hQTop,
      hMultiplicity]
  have hBReg : ReciprocalRegularSingularBounds r b := by
    intro j hj
    have hNonzero : reciprocalSourcePolynomial r d q j.val ≠ 0 := comp_X_add_C_eq_zero_iff.not.mp hj
    simpa only [rootMultiplicity_eq_natTrailingDegree] using
      reciprocalSource_regularAtNonzeroFinitePoint a ha r q hQTop hQRegular j hNonzero
  let u := (a ^ (d + 1) * (-(a⁻¹ ^ 2)) ^ ((m : ℤ) - r)) * (-1 : K) ^ (m + r)
  have hu : u ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ ha) (zpow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ha)))))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine ⟨hBTop, hBReg, hBMultiplicity, u, hu, inverseFourierPhaseIndicial_scale r m _ _ u ?_⟩
  intro j hj
  change borelLocalFaceCoefficients r b j = u * borelLocalFaceCoefficients r p₀ j
  unfold borelLocalFaceCoefficients
  rw [hBMultiplicity, if_pos hj, if_pos hj]
  have hFace := reciprocalSource_initialFace_coeff a ha r q hQRegular j (by rwa [hMultiplicity])
  dsimp only at hFace
  rw [hMultiplicity, hReflection, ordinaryReflectionTuple_coeff, reflected_first_face_sign r m j.val hj] at hFace
  change ((reciprocalSourcePolynomial r d q j.val).comp (X + C a)).coeff (m + j.val - r) = _
  rw [hFace]
  dsimp only [u, m, d]
  ring

set_option maxHeartbeats 1300000 in
/-- The selected companion supplies regularity and rational phase roots for
the literal signed reciprocal source at all nonzero finite phases. -/
theorem borelCompanion_reciprocalPhase_at_ne_zero [NumberField K] [NumberField L]
    (f : K →+* L) (a : L) (ha : a ≠ 0) (n : ℕ) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let p := fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map f
    let b := borelReciprocalPhaseTuple (n + 1) p a
    let m := (b (Fin.last (n + 1))).natTrailingDegree
    let J := inverseFourierPhaseIndicial (n + 1) m (borelLocalFaceCoefficients (n + 1) b)
    b (Fin.last (n + 1)) ≠ 0 ∧ ReciprocalRegularSingularBounds (n + 1) b ∧ J.natDegree = m ∧
      ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : L) = x := by
  let p := fun i => (sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U i).map f
  let b := borelReciprocalPhaseTuple (n + 1) p a
  let p₀ (j : Fin (n + 2)) := (p j).comp (X + C (-a⁻¹))
  let m := (p₀ (Fin.last (n + 1))).natTrailingDegree
  have hTop : p (Fin.last (n + 1)) ≠ 0 := by
    simpa only [p, sameCompanionScalarTuple, Fin.lastCases_last] using
      (Polynomial.map_eq_zero_iff f.injective).not.mpr hT
  have hReg : ReciprocalRegularSingularBounds (n + 1) p₀ :=
    borelCompanion_regularAtFinitePoint f (-a⁻¹) n c T U hT hClear hArithmetic
  obtain ⟨hBTop, hBReg, hm, u, hu, hJ⟩ := borelReciprocalPhaseTuple_face (n + 1) p a ha hTop hReg
  have hRoot := borelCompanion_phaseIndicial_atFinitePoint f (-a⁻¹) n c T U hT hClear hArithmetic
  change (b (Fin.last (n + 1))) ≠ 0 ∧ ReciprocalRegularSingularBounds (n + 1) b ∧ _
  refine ⟨hBTop, hBReg, ?_⟩
  rw [hm, hJ]
  refine ⟨?_, fun x hx => hRoot.2 x ?_⟩
  · rw [natDegree_C_mul hu]
    exact hRoot.1
  · rw [eval_mul, eval_C] at hx
    exact (mul_eq_zero.mp hx).resolve_left hu

end EValuesFactorization
