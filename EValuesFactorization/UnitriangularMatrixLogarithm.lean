import EValuesFactorization.UnitriangularLogarithm

/-! The unitriangular logarithm is polynomial in the generating matrix entries. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Polynomial Matrix BigOperators

universe u

private def binomialCurvePolynomial (k : Type*) [Field k] (r : ℕ) : k[X] :=
  Polynomial.C (r.factorial : k)⁻¹ * descPochhammer k r

private theorem binomialCurvePolynomial_eval_nat {k : Type*} [Field k] [CharZero k] (r m : ℕ) :
    (binomialCurvePolynomial k r).eval (m : k) = (m.choose r : k) := by
  have hr : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [binomialCurvePolynomial, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

private theorem matrixBinomialCurve_eval_nat {k : Type*} [Field k] [CharZero k]
    {n s : ℕ} (N : Matrix (Fin n) (Fin n) k) (hN : N ^ s = 0)
    (m : ℕ) (i j : Fin n) :
    (∑ r ∈ Finset.range s, binomialCurvePolynomial k r * Polynomial.C ((N ^ r) i j)).eval (m : k) =
      ((N + 1) ^ m) i j := by
  have hPow : (N + 1) ^ m = ∑ r ∈ Finset.range (m + 1), (m.choose r : k) • N ^ r := by
    rw [(Commute.one_right N).add_pow]
    simp only [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  let a (r : ℕ) := (m.choose r : k) * (N ^ r) i j
  have hTruncation : (∑ r ∈ Finset.range s, a r) = ∑ r ∈ Finset.range (m + 1), a r := by
    calc
      _ = ∑ r ∈ Finset.range (max s (m + 1)), a r := by
        apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
        intro r _ hr
        have hs : s ≤ r := Nat.le_of_not_lt fun h => hr (Finset.mem_range.mpr h)
        have hZero : N ^ r = 0 := by
          rw [← Nat.add_sub_of_le hs, pow_add, hN, zero_mul]
        simp only [a, hZero, Matrix.zero_apply, mul_zero]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
        intro r _ hr
        have hm : m < r := Nat.lt_of_succ_le (Nat.le_of_not_lt fun h => hr (Finset.mem_range.mpr h))
        simp only [a, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul]
  rw [hPow, Polynomial.eval_finset_sum]
  simpa only [Polynomial.eval_mul, binomialCurvePolynomial_eval_nat, Polynomial.eval_C,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hTruncation

namespace UnitriangularHopfPresentation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  (P : UnitriangularHopfPresentation k H n)

theorem matrix_sub_one_nilpotent : IsNilpotent (P.matrix.val - 1) := by
  apply isNilpotent_of_strictBlockTriangular id
  intro i j h
  change ¬i < j at h
  rcases (le_of_not_gt h).lt_or_eq with h' | h'
  · rw [Matrix.sub_apply, P.upper h', Matrix.one_apply, if_neg h'.ne', sub_zero]
  · subst j
    rw [Matrix.sub_apply, P.diagonal, Matrix.one_apply, if_pos rfl, sub_self]

/-- Matrix logarithm written as a finite polynomial in the universal matrix. -/
def matrixLogarithm : Matrix (Fin n) (Fin n) H :=
  ∑ r ∈ Finset.range P.matrix_sub_one_nilpotent.choose,
    (binomialCurvePolynomial k r).coeff 1 • (P.matrix.val - 1) ^ r

variable [CharZero k]

/-- Evaluation of the finite matrix logarithm gives the Lie matrix of the
logarithm of the evaluated point. -/
theorem matrixLogarithm_map (p : H →ₐ[k] k) :
    P.matrixLogarithm.map p = hopfLieMatrix P.matrix.val (P.logarithm p) := by
  let h : Matrix (Fin n) (Fin n) H →+* Matrix (Fin n) (Fin n) k := p.toRingHom.mapMatrix
  let N := h (P.matrix.val - 1)
  let s := P.matrix_sub_one_nilpotent.choose
  have hN : N ^ s = 0 := by
    change (h (P.matrix.val - 1)) ^ s = 0
    rw [← map_pow, P.matrix_sub_one_nilpotent.choose_spec, map_zero]
  have hNM : N = P.matrix.val.map p - 1 := by
    change h (P.matrix.val - 1) = h P.matrix.val - 1
    rw [map_sub, map_one]
  let γ := P.powerCurve p
  have hγ := P.powerCurve_isPower p
  have hCurve (i j : Fin n) : γ (P.matrix.val i j) =
      ∑ r ∈ Finset.range s, binomialCurvePolynomial k r * Polynomial.C ((N ^ r) i j) := by
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    let M := hopfPointMatrix P.matrix P.comul P.counit (A := k)
    apply polynomial_eq_of_nat_eval
    intro m
    rw [matrixBinomialCurve_eval_nat N hN, hNM, sub_add_cancel]
    have hMap := congrArg (fun w : (Matrix (Fin n) (Fin n) k)ˣ => w.val i j) (map_pow M p m)
    change (M (p ^ m)).val i j = ((M p ^ m).val) i j at hMap
    rw [Units.val_pow_eq_pow_val] at hMap
    exact (DFunLike.congr_fun (hγ m) (P.matrix.val i j)).trans hMap
  ext i j
  have hCoord : hopfLieMatrix P.matrix.val (P.logarithm p) i j = (γ (P.matrix.val i j)).coeff 1 :=
    polynomialPowerLogarithm_counit hγ _
  rw [hCoord, hCurve]
  change p ((∑ r ∈ Finset.range s, (binomialCurvePolynomial k r).coeff 1 • (P.matrix.val - 1) ^ r) i j) =
    (Polynomial.lcoeff k 1) (∑ r ∈ Finset.range s,
      binomialCurvePolynomial k r * Polynomial.C ((N ^ r) i j))
  simp only [Matrix.sum_apply, map_sum, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro r _
  change p ((binomialCurvePolynomial k r).coeff 1 • ((P.matrix.val - 1) ^ r) i j) =
    (binomialCurvePolynomial k r * Polynomial.C ((N ^ r) i j)).coeff 1
  have hPow : p (((P.matrix.val - 1) ^ r) i j) = (N ^ r) i j :=
    congrArg (fun A : Matrix (Fin n) (Fin n) k => A i j) (map_pow h (P.matrix.val - 1) r)
  rw [map_smul, hPow]
  rw [mul_comm (binomialCurvePolynomial k r) (Polynomial.C ((N ^ r) i j)), Polynomial.coeff_C_mul]
  exact mul_comm _ _

end UnitriangularHopfPresentation

end

end EValuesFactorization
