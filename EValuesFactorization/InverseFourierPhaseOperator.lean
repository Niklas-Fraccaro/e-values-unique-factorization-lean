import EValuesFactorization.BorelFourierPhaseIndicial
import EValuesFactorization.LaurentFourierGauge

/-! The leading indicial coefficient of the translated inverse Fourier
operator, acting in the genuine reciprocal Laurent coordinate. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Apply ordinary differentiation to a Laurent amplitude after removing
the factor `z^ν` in the reciprocal coordinate. -/
def inverseFourierPhaseDerivative (ν : K) (f : K⸨X⸩) : K⸨X⸩ :=
  single (1 : ℤ) ν * f + laurentInfinityDerivation f

private theorem laurentEuler_single (n : ℤ) (c : K) :
    laurentEuler (single n c) = single n ((n : K) * c) := by
  ext j
  rw [laurentEuler_coeff, coeff_single, coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem inverseFourierPhaseDerivative_single (ν : K) (n : ℤ) (c : K) :
    inverseFourierPhaseDerivative ν (single n c) = single (n + 1) ((ν - (n : K)) * c) := by
  rw [inverseFourierPhaseDerivative, laurentInfinityDerivation_apply, laurentEuler_single,
    single_mul_single, single_mul_single, one_mul]
  rw [add_comm 1 n]
  ext i
  rw [HahnSeries.coeff_add, HahnSeries.coeff_neg]
  by_cases h : i = n + 1
  · simp [coeff_single, h]
    ring
  · simp [coeff_single, h]

theorem inverseFourierPhaseDerivative_iterate_single (ν : K) (n : ℤ) (c : K) (l : ℕ) :
    (inverseFourierPhaseDerivative ν)^[l] (single n c) =
      single (n + (l : ℤ)) ((descPochhammer K l).eval (ν - (n : K)) * c) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, inverseFourierPhaseDerivative_single, descPochhammer_succ_eval]
    have hIndex : n + (l : ℤ) + 1 = n + ((l + 1 : ℕ) : ℤ) := by omega
    rw [hIndex, Int.cast_add, Int.cast_natCast]
    congr 1
    ring

/-- The inverse Fourier action of the translated source tuple after the
matching linear exponential has been removed. The source powers and
derivatives are kept in the original order in each Weyl monomial. -/
def inverseFourierPhaseOperator (r : ℕ) (p : Fin (r + 1) → K[X]) (ν : K) (f : K⸨X⸩) : K⸨X⸩ :=
  ∑ j : Fin (r + 1), ∑ l ∈ (p j).support,
    (inverseFourierPhaseDerivative ν)^[l] (single (-(j.val : ℤ)) ((-1 : K) ^ j.val * (p j).coeff l) * f)

private theorem inverseFourierPhaseOperator_one_term (r : ℕ) (p : Fin (r + 1) → K[X]) (ν : K)
    (j : Fin (r + 1)) (l : ℕ) :
    (inverseFourierPhaseDerivative ν)^[l]
      (single (-(j.val : ℤ)) ((-1 : K) ^ j.val * (p j).coeff l) * (1 : K⸨X⸩)) =
      single ((l : ℤ) - j.val)
        ((-1 : K) ^ j.val * (p j).coeff l * (descPochhammer K l).eval (ν + (j.val : K))) := by
  rw [mul_one, inverseFourierPhaseDerivative_iterate_single, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
  have h : -(j.val : ℤ) + (l : ℤ) = (l : ℤ) - j.val := by omega
  rw [h, mul_comm]

set_option maxHeartbeats 850000 in
/-- The actual reciprocal Laurent coefficient of the phase-transformed
operator is the descending-factorial indicial polynomial of the Borel face. -/
theorem inverseFourierPhaseOperator_indicial (r m : ℕ) (p : Fin (r + 1) → K[X]) (ν : K) :
    (inverseFourierPhaseOperator r p ν 1).coeff ((m : ℤ) - r) =
      (inverseFourierPhaseIndicial r m (fun j => (p j).coeff (m + j.val - r))).eval ν := by
  classical
  rw [inverseFourierPhaseOperator, inverseFourierPhaseIndicial, HahnSeries.coeff_sum, eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [HahnSeries.coeff_sum]
  simp only [inverseFourierPhaseOperator_one_term]
  by_cases hj : r ≤ m + j.val
  · let l₀ := m + j.val - r
    have hl₀ : (l₀ : ℤ) - (j.val : ℤ) = (m : ℤ) - r := by
      dsimp only [l₀]
      omega
    rw [Finset.sum_eq_single l₀]
    · rw [← hl₀, coeff_single_same]
      simp only [if_pos hj, eval_mul, eval_C, eval_comp, eval_add, eval_X, l₀]
    · intro l _ hl
      apply coeff_single_of_ne
      intro he
      apply hl
      rw [← hl₀] at he
      omega
    · intro hl
      have hZero : (p j).coeff l₀ = 0 := by
        by_contra hn
        exact hl (Polynomial.mem_support_iff.mpr hn)
      simp [hZero, coeff_single]
  · rw [if_neg hj, eval_zero]
    apply Finset.sum_eq_zero
    intro l _
    apply coeff_single_of_ne
    omega

/-- Finite Fuchs inequalities exclude every smaller power in the local
inverse Fourier face after removing its linear phase. -/
theorem inverseFourierPhaseOperator_coeff_zero_below (r : ℕ) (p : Fin (r + 1) → K[X])
    (hFuchs : ∀ j, p j ≠ 0 →
      (p (Fin.last r)).natTrailingDegree + j.val ≤ (p j).natTrailingDegree + r)
    (ν : K) (w : ℤ) (hw : w < ((p (Fin.last r)).natTrailingDegree : ℤ) - r) :
    (inverseFourierPhaseOperator r p ν 1).coeff w = 0 := by
  classical
  rw [inverseFourierPhaseOperator, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro l hl
  rw [inverseFourierPhaseOperator_one_term]
  apply coeff_single_of_ne
  have hl₀ := Polynomial.mem_support_iff.mp hl
  have hj : p j ≠ 0 := fun h => hl₀ (by simp [h])
  have hTrailing : (p j).natTrailingDegree ≤ l := natTrailingDegree_le_of_ne_zero hl₀
  have hDegree := (hFuchs j hj).trans (Nat.add_le_add_right hTrailing r)
  omega

private theorem inverseFourierPhaseDerivative_coeff (ν : K) (f : K⸨X⸩) (k : ℤ) :
    (inverseFourierPhaseDerivative ν f).coeff (k + 1) = (ν - (k : K)) * f.coeff k := by
  rw [inverseFourierPhaseDerivative, laurentInfinityDerivation_apply, HahnSeries.coeff_add, HahnSeries.coeff_neg,
    HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add, one_mul, laurentEuler_coeff]
  ring

/-- The phase derivative on every Laurent coefficient is an exact falling
product, including negative exponents. -/
theorem inverseFourierPhaseDerivative_iterate_coeff (ν : K) (f : K⸨X⸩) (k : ℤ) (l : ℕ) :
    ((inverseFourierPhaseDerivative ν)^[l] f).coeff (k + (l : ℤ)) =
      (descPochhammer K l).eval (ν - (k : K)) * f.coeff k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', show k + ((l + 1 : ℕ) : ℤ) = (k + (l : ℤ)) + 1 by omega,
      inverseFourierPhaseDerivative_coeff, ih, descPochhammer_succ_eval, Int.cast_add, Int.cast_natCast]
    ring

end EValuesFactorization
