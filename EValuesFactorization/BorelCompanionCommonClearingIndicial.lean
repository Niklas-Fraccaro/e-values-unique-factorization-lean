import EValuesFactorization.BorelFinitePhaseIndicial

/-! Common polynomial clearings preserve the ordinary local indicial roots. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K]

private theorem coeff_mul_at_trailing_bound (P Q : K[X]) (a b : ℕ)
    (hP : ∀ i < a, P.coeff i = 0) (hQ : ∀ i < b, Q.coeff i = 0) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (a, b)
  · intro ij hij hne
    have hAdd := Finset.mem_antidiagonal.mp hij
    by_cases h : ij.1 < a
    · rw [hP _ h, zero_mul]
    have h' : ij.2 < b := by
      by_contra! h₂
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [hQ _ h', mul_zero]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

/-- A nonzero common factor cannot affect the Fuchs inequalities
of a tuple with nonzero leading derivative coefficient. -/
theorem reciprocalRegularSingularBounds_of_common_factor (r : ℕ) (p : Fin (r + 1) → K[X])
    (H : K[X]) (hH : H ≠ 0) (hTop : p (Fin.last r) ≠ 0)
    (h : ReciprocalRegularSingularBounds r (fun j => H * p j)) : ReciprocalRegularSingularBounds r p := by
  intro j hj
  have h' := h j (mul_ne_zero hH hj)
  change (H * p (Fin.last r)).natTrailingDegree + j.val ≤ (H * p j).natTrailingDegree + r at h'
  rw [natTrailingDegree_mul hH hTop, natTrailingDegree_mul hH hj] at h'
  omega

/-- The local indicial polynomial discards the common polynomial factor
up to multiplication by its nonzero first coefficient. -/
theorem borelLocalIndicial_common_factor (r : ℕ) (p : Fin (r + 1) → K[X])
    (H : K[X]) (hH : H ≠ 0) (hTop : p (Fin.last r) ≠ 0) (hReg : ReciprocalRegularSingularBounds r p) :
    borelLocalIndicial r (borelLocalFaceCoefficients r (fun j => H * p j)) =
      C (H.coeff H.natTrailingDegree) * borelLocalIndicial r (borelLocalFaceCoefficients r p) := by
  rw [borelLocalIndicial, borelLocalIndicial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← C_mul]
  congr 2
  simp only [borelLocalFaceCoefficients, natTrailingDegree_mul hH hTop]
  let a := H.natTrailingDegree
  let m := (p (Fin.last r)).natTrailingDegree
  by_cases hj : r ≤ m + j.val
  · have hj' : r ≤ a + m + j.val := by omega
    rw [if_pos hj, if_pos hj']
    have hIdx : a + m + j.val - r = a + (m + j.val - r) := by omega
    rw [hIdx]
    apply coeff_mul_at_trailing_bound H (p j)
    · exact fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
    · intro i hi
      by_cases hp : p j = 0
      · rw [hp, coeff_zero]
      apply coeff_eq_zero_of_lt_natTrailingDegree
      have h := hReg j hp
      change m + j.val ≤ (p j).natTrailingDegree + r at h
      omega
  · rw [if_neg hj, mul_zero]
    by_cases hj' : r ≤ a + m + j.val
    · rw [if_pos hj']
      by_cases hp : p j = 0
      · rw [hp, mul_zero, coeff_zero]
      apply coeff_eq_zero_of_lt_natTrailingDegree
      rw [natTrailingDegree_mul hH hp]
      omega
    · rw [if_neg hj']

variable [NumberField K]

set_option maxHeartbeats 1300000 in
/-- The original number-field companion has a rational ordinary indicial
polynomial at zero under the exact divided arithmetic hypothesis. -/
theorem borelCompanion_localIndicial_rational_roots (n : ℕ) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
    ∀ x, (borelLocalIndicial (n + 1) (borelLocalFaceCoefficients (n + 1) p)).eval x = 0 →
      ∃ q : ℚ, (q : K) = x := by
  let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
  change ∀ x, (borelLocalIndicial (n + 1) (borelLocalFaceCoefficients (n + 1) p)).eval x = 0 → _
  have hReg := hArithmetic.reciprocalRegularSingularBounds n c T U hT hClear
  have hLower (j : Fin (n + 1)) (hj : U (Fin.last n) j ≠ 0) :
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1) := by
    have hLast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    have hP : p j.castSucc ≠ 0 := by
      simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, hLast, neg_ne_zero] using hj
    simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, Fin.lastCases_last, hLast,
      natTrailingDegree_neg, Fin.coe_castSucc] using hReg j.castSucc hP
  intro x hx
  rw [borelLocalIndicial_eval_companion n T U hT x] at hx
  exact borelRegularResidueIndicial_rational_roots n c T U hT hClear hLower hArithmetic x
    ((mul_eq_zero.mp hx).resolve_left (coeff_natTrailingDegree_ne_zero.mpr hT))

/-- Any exact integral clearing of a reciprocal companion can be used to
prove the phase roots of its original polynomial tuple. -/
theorem borelCompanion_phaseIndicial_of_common_clearing (n : ℕ)
    (p : Fin ((n + 1) + 1) → K[X]) (hTop : p (Fin.last (n + 1)) ≠ 0)
    (H : K[X]) (hH : H ≠ 0) (c : Fin (n + 1) → RatFunc K)
    (T : K[X]) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j) (hArithmetic : HasSubfactorialConnectionDenominators T U)
    (hScalar : sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U = fun j => H * p j) :
    let r := n + 1
    let m := (p (Fin.last r)).natTrailingDegree
    let J := inverseFourierPhaseIndicial r m (borelLocalFaceCoefficients r p)
    ReciprocalRegularSingularBounds r p ∧ J.natDegree = m ∧ ∀ x, J.eval x = 0 → ∃ q : ℚ, (q : K) = x := by
  let r := n + 1
  let m := (p (Fin.last r)).natTrailingDegree
  let C₀ := borelLocalFaceCoefficients r p
  let J := inverseFourierPhaseIndicial r m C₀
  have hRegScaled := hArithmetic.reciprocalRegularSingularBounds n c T U hT hClear
  rw [hScalar] at hRegScaled
  have hReg := reciprocalRegularSingularBounds_of_common_factor r p H hH hTop hRegScaled
  have hRatScaled := borelCompanion_localIndicial_rational_roots n c T U hT hClear hArithmetic
  change ∀ x, (borelLocalIndicial r (borelLocalFaceCoefficients r
    (sameCompanionScalarTuple r (Nat.succ_pos n) T U))).eval x = 0 → _ at hRatScaled
  rw [hScalar, borelLocalIndicial_common_factor r p H hH hTop hReg] at hRatScaled
  have hRat (x : K) (hx : (borelLocalIndicial r C₀).eval x = 0) : ∃ q : ℚ, (q : K) = x := by
    apply hRatScaled x
    rw [eval_mul, hx, mul_zero]
  have hTopFace : C₀ (Fin.last r) = (p (Fin.last r)).coeff m := by
    simp only [C₀, borelLocalFaceCoefficients, m, Fin.val_last, if_pos (by omega : r ≤ m + r), Nat.add_sub_cancel]
  refine ⟨hReg, inverseFourierPhaseIndicial_natDegree r m C₀ (by rw [hTopFace]; exact coeff_natTrailingDegree_ne_zero.mpr hTop), ?_⟩
  apply inverseFourierPhaseIndicial_rational_roots C₀ (fun j hj => ?_) hRat
  exact if_neg (not_le_of_gt hj)

end EValuesFactorization
