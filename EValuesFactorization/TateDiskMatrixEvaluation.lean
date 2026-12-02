import EValuesFactorization.TateDiskDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.Matrix

/-! Continuous evaluation on the closed disk at a matrix with small spectrum. -/

noncomputable section

open Finset Polynomial UniformSpace.Completion
open scoped NNReal

namespace EValuesFactorization

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem gaussNNNorm_X_sub_C_eq {s : ℝ≥0} {a : K} (ha : ‖a‖₊ ≤ s) :
    gaussNNNorm s (X - C a) = s := by
  have hX : gaussNNNorm s (X : K[X]) = s := by
    simp [gaussNNNorm, Polynomial.support_X one_ne_zero]
  apply le_antisymm
  · have h := gaussNNNorm_add_le_max s (X : K[X]) (-C a)
    rw [← sub_eq_add_neg, gaussNNNorm_neg, gaussNNNorm_C, hX] at h
    exact h.trans (max_le le_rfl ha)
  · have hCoeff : (X - C a : K[X]).coeff 1 = 1 := by simp
    have h := gaussNNNorm_coeff_le s (X - C a : K[X]) 1
    rw [hCoeff, nnnorm_one, pow_one, one_mul] at h
    exact h

/-- A split monic polynomial with all roots in the disk is distinguished
for its weighted Gauss norm. -/
theorem gaussNNNorm_eq_pow_of_splits_of_roots_le {s : ℝ≥0} (hs : 0 < s) {q : K[X]}
    (hq : q.Monic) (hSplit : q.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ q.roots, ‖a‖₊ ≤ s) :
    gaussNNNorm s q = s ^ q.natDegree := by
  have h (S : Multiset K) : (∀ a ∈ S, ‖a‖₊ ≤ s) →
      gaussNNNorm s (S.map fun a => X - C a).prod = s ^ S.card := by
    induction S using Multiset.induction_on with
    | empty => intro _; simpa using gaussNNNorm_C (K := K) s 1
    | cons a S ih =>
      intro hS
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, gaussNNNorm_mul hs,
        gaussNNNorm_X_sub_C_eq (hS a (Multiset.mem_cons_self _ _)),
        ih (fun b hb => hS b (Multiset.mem_cons_of_mem hb)), pow_succ, mul_comm]
  have hCard : q.natDegree = q.roots.card := by simpa using natDegree_eq_card_roots hSplit
  rw [hCard, ← h q.roots hRoots, ← eq_prod_roots_of_monic_of_splits_id hq hSplit]

namespace TateDisk

variable {s : ℝ≥0} [Fact (0 < s)] {r : ℕ}

private def polynomialMatrixEval (C : Matrix (Fin r) (Fin r) K) :
    GaussPolynomial K s →+* Matrix (Fin r) (Fin r) K :=
  (aeval C).toRingHom

private theorem polynomialMatrixEval_entry_le (C : Matrix (Fin r) (Fin r) K)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm s q = s ^ q.natDegree)
    (hAnn : aeval C q = 0) (i j : Fin r) (P : GaussPolynomial K s) :
    ‖polynomialMatrixEval C P i j‖ ≤
      ‖P‖ * ∑ k ∈ range (q.natDegree + 1), ‖(C ^ k) i j‖ / (s : ℝ) ^ k := by
  let R : K[X] := (P : K[X]) %ₘ q
  have hEq : aeval C (P : K[X]) = aeval C R := by
    nth_rewrite 1 [← Polynomial.modByMonic_add_div (P : K[X]) hq]
    rw [map_add, map_mul, hAnn, zero_mul, add_zero]
  have hDeg : R.natDegree < q.natDegree + 1 :=
    (Polynomial.natDegree_le_natDegree (Polynomial.degree_modByMonic_lt (P : K[X]) hq).le).trans_lt
      (Nat.lt_succ_self _)
  have hPos : 0 < (s : ℝ) := NNReal.coe_pos.mpr Fact.out
  have hCoeff (k : ℕ) : ‖R.coeff k‖ ≤ ‖P‖ / (s : ℝ) ^ k := by
    apply (le_div_iff₀ (pow_pos hPos k)).mpr
    change ‖R.coeff k‖ * (s : ℝ) ^ k ≤ (gaussNNNorm s (P : K[X]) : ℝ)
    exact_mod_cast (gaussNNNorm_coeff_le s R k).trans
      ((gaussNNNorm_div_mod_by_monic Fact.out hq hqNorm (P : K[X])).2)
  change ‖(aeval C (P : K[X])) i j‖ ≤ _
  rw [hEq, aeval_eq_sum_range' hDeg]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [_root_.norm_mul]
  calc
    ‖R.coeff k‖ * ‖(C ^ k) i j‖ ≤ (‖P‖ / (s : ℝ) ^ k) * ‖(C ^ k) i j‖ :=
      mul_le_mul_of_nonneg_right (hCoeff k) (norm_nonneg _)
    _ = ‖P‖ * (‖(C ^ k) i j‖ / (s : ℝ) ^ k) := by ring

private theorem continuous_polynomialMatrixEval (C : Matrix (Fin r) (Fin r) K)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm s q = s ^ q.natDegree)
    (hAnn : aeval C q = 0) :
    Continuous (polynomialMatrixEval (s := s) C) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let M : ℝ≥0 := ∑ k ∈ range (q.natDegree + 1), ‖(C ^ k) i j‖₊ / s ^ k
  apply (LipschitzWith.of_dist_le_mul (K := M) ?_).continuous
  intro P Q
  rw [dist_eq_norm, ← Matrix.sub_apply, ← map_sub (polynomialMatrixEval C), dist_eq_norm, mul_comm]
  simpa only [M, NNReal.coe_sum, NNReal.coe_div, NNReal.coe_pow] using
    polynomialMatrixEval_entry_le C hq hqNorm hAnn i j (P - Q)

variable [CompleteSpace K]

/-- Polynomial evaluation extends to the completed disk when the matrix is
annihilated by a monic polynomial distinguished for this radius. -/
def evalMatrix (C : Matrix (Fin r) (Fin r) K)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm s q = s ^ q.natDegree)
    (hAnn : aeval C q = 0) : TateDisk K s →+* Matrix (Fin r) (Fin r) K :=
  extensionHom (polynomialMatrixEval C) (continuous_polynomialMatrixEval C hq hqNorm hAnn)

theorem continuous_evalMatrix (C : Matrix (Fin r) (Fin r) K)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm s q = s ^ q.natDegree)
    (hAnn : aeval C q = 0) :
    Continuous (evalMatrix C hq hqNorm hAnn) :=
  UniformSpace.Completion.continuous_extension

@[simp] theorem evalMatrix_coe (C : Matrix (Fin r) (Fin r) K)
    {q : K[X]} (hq : q.Monic) (hqNorm : gaussNNNorm s q = s ^ q.natDegree)
    (hAnn : aeval C q = 0) (P : GaussPolynomial K s) :
    evalMatrix C hq hqNorm hAnn (P : TateDisk K s) = aeval C (P : K[X]) :=
  extensionHom_coe _ _ P

end TateDisk

end EValuesFactorization
