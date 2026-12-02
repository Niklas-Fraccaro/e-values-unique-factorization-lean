import IntegralRationalMatrixClearing
import PolynomialConnectionClearing
import Stage14RationalOrdinaryDerivation

/-! Linear degree bounds for the pinned cleared connection recurrence. -/

noncomputable section

open Polynomial StrictEUnit

namespace EValuesFactorization

variable {K : Type*} [Field K] {r : ℕ}

/-- Every polynomial in the cleared iterated connection has degree growing
at most linearly, with a constant depending on the original clearing. -/
theorem natDegree_polynomialConnectionSequence_le
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (D : ℕ) (hT : T.natDegree ≤ D) (hU : ∀ i j, (U i j).natDegree ≤ D) :
    ∀ n i j, (polynomialConnectionSequence T U n i j).natDegree ≤ D * n := by
  have hTd : T.derivative.natDegree ≤ D :=
    (natDegree_derivative_le T).trans ((Nat.sub_le _ _).trans hT)
  intro n
  induction n with
  | zero =>
      intro i j
      simp only [polynomialConnectionSequence, Matrix.one_apply, mul_zero]
      split_ifs <;> simp
  | succ n ih =>
      intro i j
      let W := polynomialConnectionSequence T U n
      change (T * (W i j).derivative - (n : K[X]) * T.derivative * W i j +
        ∑ l : Fin r, W i l * U l j).natDegree ≤ D * (n + 1)
      rw [Nat.mul_succ]
      apply natDegree_add_le_of_degree_le
      · apply (natDegree_sub_le _ _).trans
        apply max_le
        · have hd : (W i j).derivative.natDegree ≤ D * n :=
            (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (ih i j))
          simpa only [add_comm D] using natDegree_mul_le_of_le hT hd
        · have hScale : ((n : K[X]) * T.derivative).natDegree ≤ D := by
            have h := natDegree_mul_le_of_le (natDegree_natCast n).le hTd
            simpa only [zero_add] using h
          simpa only [add_comm D] using natDegree_mul_le_of_le hScale (ih i j)
      · exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_mul_le_of_le (ih i l) (hU l j)

/-- Dividing by the constant factorial preserves the same degree bound. -/
theorem natDegree_dividedPolynomialConnectionSequence_le [CharZero K]
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (D : ℕ)
    (hT : T.natDegree ≤ D) (hU : ∀ i j, (U i j).natDegree ≤ D) (n : ℕ) (i j : Fin r) :
    (dividedPolynomialConnectionSequence T U n i j).natDegree ≤ D * n :=
  (natDegree_C_mul_le _ _).trans (natDegree_polynomialConnectionSequence_le T U D hT hU n i j)

/-- The pinned rational connection coefficient is exactly the quotient of the
divided connection polynomial by the corresponding power of its denominator. -/
theorem divided_rationalConnectionSequence_eq_cleared_quotient [CharZero K]
    (A : Matrix (Fin r) (Fin r) (RatFunc K)) (T : K[X]) (T₀ : T ≠ 0)
    (U : Matrix (Fin r) (Fin r) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * A i j) (n : ℕ) (i j : Fin r) :
    (n.factorial : RatFunc K)⁻¹ * matrixConnectionSequence stage14_rationalOrdinaryDerivation A n i j =
      algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
        algebraMap K[X] (RatFunc K) (T ^ n) := by
  have hT : algebraMap K[X] (RatFunc K) (T ^ n) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero n T₀))
  apply (eq_div_iff hT).mpr
  rw [dividedPolynomialConnectionSequence_map stage14_rationalOrdinaryDerivation _
    stage14_rationalOrdinaryDerivation_polynomial T U A hClear n i j, map_pow]
  ring

/-- The numerator degree estimate for the actual rational coefficient sequence
is available for every finite rational matrix by clearing one polynomial. -/
theorem exists_linearDegree_clearing_rationalConnectionSequence [CharZero K]
    (A : Matrix (Fin r) (Fin r) (RatFunc K)) :
    ∃ (T : K[X]) (D : ℕ) (P : ℕ → Matrix (Fin r) (Fin r) K[X]), T ≠ 0 ∧
      (∀ n i j, (P n i j).natDegree ≤ D * n) ∧
      (∀ n i j, (n.factorial : RatFunc K)⁻¹ *
        matrixConnectionSequence stage14_rationalOrdinaryDerivation A n i j =
          algebraMap K[X] (RatFunc K) (P n i j) / algebraMap K[X] (RatFunc K) (T ^ n)) := by
  obtain ⟨T, hT, U, hU⟩ := exists_polynomial_matrix_clearing K r A
  let D := max T.natDegree (Finset.univ.sup
    (fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree))
  have hD₁ : T.natDegree ≤ D := le_max_left _ _
  have hD₂ (i j : Fin r) : (U i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun ij : Fin r × Fin r => (U ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  exact ⟨T, D, dividedPolynomialConnectionSequence T U, hT,
    natDegree_dividedPolynomialConnectionSequence_le T U D hD₁ hD₂,
    divided_rationalConnectionSequence_eq_cleared_quotient A T hT U hU⟩

end EValuesFactorization
