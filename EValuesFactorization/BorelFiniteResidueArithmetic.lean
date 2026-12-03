import EValuesFactorization.BorelFiniteSingularityRegularity
import WideEIntegralClosed.BroadIndicialRationality

/-! Rational indicial roots for the exact Borel companion over its number field. -/

noncomputable section

open NumberField Polynomial StrictEUnit WideE WideEIntegralClosed
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The local residue of the selected regular Borel companion has rational
exponents. The clearing polynomial can have arbitrary number-field
coefficients, as needed after translating a finite singular point. -/
theorem borelRegularResidueIndicial_rational_roots
    (n : ℕ) (c : Fin (n + 1) → RatFunc K) (T : K[X])
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j)
    (hRegular : ∀ j, U (Fin.last n) j ≠ 0 →
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1))
    (hArithmetic : HasSubfactorialConnectionDenominators T U) (x : K)
    (hx : (regularResidueIndicial n (T.coeff T.natTrailingDegree)
      (polynomialCompanionFace n 1 1 T U)).eval x = 0) : ∃ q : ℚ, (q : K) = x := by
  by_cases ht : T.natTrailingDegree = 0
  · have hOrdinary := regularResidueIndicial_ordinary_eq_desc (RingHom.id K) n T U ht
    rw [show (regularResidueIndicial n (T.coeff T.natTrailingDegree)
        (polynomialCompanionFace n 1 1 T U)) = descPochhammer K (n + 1) from hOrdinary] at hx
    obtain ⟨j, _, hj⟩ := (descPochhammer_eval_eq_zero_iff_natCast (n + 1) x).mp hx
    exact ⟨j, by exact_mod_cast hj.symm⟩
  let τ := T.coeff T.natTrailingDegree
  let β := polynomialCompanionFace n 1 1 T U
  let e (j : Fin (n + 1)) := (descPochhammer K j.val).eval x
  obtain ⟨b, hb, hbe⟩ := exists_positive_nat_integral_vector e
  obtain ⟨q, hq, hqτ⟩ := exists_positive_nat_integral_vector (fun _ : Fin 1 => τ⁻¹)
  have hqIntegral : IsIntegral ℤ (q : K) := by
    simpa only [map_natCast, Int.cast_natCast] using
      (isIntegral_algebraMap (R := ℤ) (A := K) (x := (q : ℤ)))
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast hb
  apply subfactorial_binomial_rational x (Algebra.IsIntegral.isIntegral x)
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := hArithmetic (ε / 2) (by positivity)
  obtain ⟨D, hD, hExp⟩ := exists_exp_pow_le_factorial_rpow (q : ℝ) (ε / 2) hq₁ (by positivity)
  refine ⟨(b : ℝ) * (C * D), one_le_mul_of_one_le_of_one_le hb₁
    (one_le_mul_of_one_le_of_one_le hC hD), fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨b * (d * q ^ s), Nat.mul_pos hb (Nat.mul_pos hd (pow_pos hq s)), ?_, ?_⟩
  · push_cast
    calc
      _ ≤ (b : ℝ) * ((C * (s.factorial : ℝ) ^ (ε / 2)) * (D * (s.factorial : ℝ) ^ (ε / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hdb (hExp s) (by positivity) (by positivity)) (by positivity)
      _ = (b : ℝ) * (C * D) * (s.factorial : ℝ) ^ ε := by
        have hPow : (s.factorial : ℝ) ^ (ε / 2) * (s.factorial : ℝ) ^ (ε / 2) =
            (s.factorial : ℝ) ^ ε := by rw [← Real.rpow_add (by positivity), add_halves]
        rw [← hPow]
        ring
  · intro m hm
    have hτPow : IsIntegral ℤ ((q : K) ^ s * τ⁻¹ ^ m) := by
      have hRewrite : (q : K) ^ s * τ⁻¹ ^ m = (q : K) ^ (s - m) * ((q : K) * τ⁻¹) ^ m := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
      rw [hRewrite]
      exact (hqIntegral.pow _).mul ((hqτ 0).pow m)
    have hRow (j : Fin (n + 1)) :
        IsIntegral ℤ (((d * q ^ s : ℕ) : K) * regularResidueBinomialRow n τ β m j) := by
      let a := polynomialConnectionFaceRow n 1 1 T U m j
      have ha : IsIntegral ℤ ((d : K) * a / (m.factorial : K)) :=
        polynomialConnectionSequence_expanded_integral T U m d 1 Nat.one_pos 0 j
          (irregularPolynomialWeight 1 T.natTrailingDegree 1 m j.val) (hInt m hm 0 j)
      have hEq : ((d * q ^ s : ℕ) : K) * regularResidueBinomialRow n τ β m j =
          ((d : K) * a / (m.factorial : K)) * ((q : K) ^ s * τ⁻¹ ^ m) := by
        rw [regularResidueBinomialRow_eq_normalized_face n c T U hT hClear
          (Nat.pos_of_ne_zero ht) hRegular m j]
        change ((d * q ^ s : ℕ) : K) * (a / ((m.factorial : K) * τ ^ m)) = _
        push_cast
        simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
        ring
      rw [hEq]
      exact ha.mul hτPow
    rw [← regularResidueBinomialRow_indicial_pairing n τ β x hx m]
    change IsIntegral ℤ (((b * (d * q ^ s) : ℕ) : K) *
      ∑ j, regularResidueBinomialRow n τ β m j * e j)
    rw [Finset.mul_sum]
    apply IsIntegral.sum
    intro j _
    convert (hRow j).mul (hbe j) using 1
    push_cast
    ring

end EValuesFactorization
