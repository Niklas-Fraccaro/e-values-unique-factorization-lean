import WideE.ReciprocalRegularity

/-! Arithmetic of the exact sign reflection used by the selected Borel tuple. -/

noncomputable section

open Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] {r : ℕ}

/-- Reflect only the ordinary Borel variable. -/
def borelReflect : K[X] →+* K[X] := Polynomial.compRingHom (-X)

private theorem borelReflect_derivative (p : K[X]) :
    (borelReflect p).derivative = -borelReflect p.derivative := by
  change (p.comp (-X)).derivative = -p.derivative.comp (-X)
  rw [derivative_comp, derivative_neg, derivative_X]
  ring

theorem borelReflect_coeff (p : K[X]) (k : ℕ) : (borelReflect p).coeff k = p.coeff k * (-1 : K) ^ k := by
  change (p.comp (-X)).coeff k = _
  rw [show -(X : K[X]) = C (-1 : K) * X by simp, comp_C_mul_X_coeff]

/-- The reflected cleared companion incorporates the signs of its literal
derivative-jet basis, so that each original shift coefficient remains one. -/
def borelReflectedConnectionNumerator (U : Matrix (Fin r) (Fin r) K[X]) :
    Matrix (Fin r) (Fin r) K[X] := fun i j => -C ((-1 : K) ^ i.val * (-1 : K) ^ j.val) * borelReflect (U i j)

private theorem polynomialConnectionSequence_borelReflect (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (n : ℕ) (i j : Fin r) :
    polynomialConnectionSequence (borelReflect T) (borelReflectedConnectionNumerator U) n i j =
      C ((-1 : K) ^ n * (-1 : K) ^ i.val * (-1 : K) ^ j.val) *
        borelReflect (polynomialConnectionSequence T U n i j) := by
  classical
  have hSq (a : ℕ) : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  induction n generalizing i j with
  | zero =>
    simp only [polynomialConnectionSequence, Matrix.one_apply]
    split_ifs with h
    · subst j
      simp [hSq]
    · simp
  | succ n ih =>
    let c (a : ℕ) (i j : Fin r) := C ((-1 : K) ^ a * (-1 : K) ^ i.val * (-1 : K) ^ j.val)
    have hSign (i j : Fin r) : c (n + 1) i j = -c n i j := by
      simp only [c, pow_succ (-1 : K) n, mul_neg_one, neg_mul, C_neg]
    have hIH (u v : Fin r) : polynomialConnectionSequence (borelReflect T)
        (borelReflectedConnectionNumerator U) n u v = c n u v * borelReflect (polynomialConnectionSequence T U n u v) := ih u v
    have hTerm (l : Fin r) : c n i l * borelReflect (polynomialConnectionSequence T U n i l) *
        borelReflectedConnectionNumerator U l j =
      c (n + 1) i j * borelReflect (polynomialConnectionSequence T U n i l * U l j) := by
      have hC : c n i l * -C ((-1 : K) ^ l.val * (-1 : K) ^ j.val) = c (n + 1) i j := by
        unfold c
        rw [← C_neg, ← C_mul]
        congr 1
        calc
          _ = (-1 : K) ^ n * (-1 : K) ^ i.val * (-1 : K) ^ j.val * (-1) *
              ((-1 : K) ^ l.val * (-1 : K) ^ l.val) := by ring
          _ = _ := by rw [hSq, mul_one, pow_succ]; ring
      rw [borelReflectedConnectionNumerator, map_mul (borelReflect) (polynomialConnectionSequence T U n i l) (U l j), ← hC]
      ring
    have hDer (u v : Fin r) : (c n u v * borelReflect (polynomialConnectionSequence T U n u v)).derivative =
        c n u v * -borelReflect (polynomialConnectionSequence T U n u v).derivative := by
      dsimp only [c]
      rw [derivative_C_mul, borelReflect_derivative]
    change polynomialConnectionSequence (borelReflect T) (borelReflectedConnectionNumerator U) (n + 1) i j =
      c (n + 1) i j * borelReflect (polynomialConnectionSequence T U (n + 1) i j)
    rw [polynomialConnectionSequence, polynomialConnectionSequence]
    simp only [hIH, hDer, borelReflect_derivative T, hTerm, ← Finset.mul_sum, hSign,
      map_sub, map_add, map_mul, map_natCast, map_sum]
    ring

set_option maxHeartbeats 1300000 in
/-- Reflection introduces only signs, preserving every chosen divided-prefix clearing integer. -/
theorem hasSubfactorialConnectionDenominators_borelReflect [CharZero K]
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (h : HasSubfactorialConnectionDenominators T U) :
    HasSubfactorialConnectionDenominators (borelReflect T) (borelReflectedConnectionNumerator U) := by
  intro ε hε
  obtain ⟨C₀, hC₀, hBound⟩ := h ε hε
  refine ⟨C₀, hC₀, fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨d, hd, hdb, fun n hn i j k => ?_⟩
  have hSequence : dividedPolynomialConnectionSequence (borelReflect T) (borelReflectedConnectionNumerator U) n i j =
      C ((-1 : K) ^ n * (-1 : K) ^ i.val * (-1 : K) ^ j.val) *
        borelReflect (dividedPolynomialConnectionSequence T U n i j) := by
    unfold dividedPolynomialConnectionSequence
    rw [polynomialConnectionSequence_borelReflect, map_mul (borelReflect) (C ((n.factorial : K)⁻¹))
      (polynomialConnectionSequence T U n i j), show ∀ a : K, borelReflect (C a) = C a from fun a => C_comp]
    ring
  rw [hSequence, coeff_C_mul, borelReflect_coeff, mul_left_comm (d : K), ← mul_assoc (d : K)]
  apply IsIntegral.mul
  · exact ((isIntegral_one.neg.pow n).mul (isIntegral_one.neg.pow i.val)).mul (isIntegral_one.neg.pow j.val)
  · exact (hInt n hn i j k).mul (isIntegral_one.neg.pow k)

end EValuesFactorization
