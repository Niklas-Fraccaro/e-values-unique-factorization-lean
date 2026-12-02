import EValuesFactorization.EulerReductionSmallDivisors
import EValuesFactorization.MatrixSpectralProjectors
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The characteristic roots of the Euler commutator are differences of residue roots. -/

noncomputable section

open Polynomial Finset
open scoped Matrix

namespace EValuesFactorization

variable {K J : Type*} [NontriviallyNormedField K] [Fintype J] [DecidableEq J]

private def flattenMatrix : Matrix J J K ≃ₗ[K] ((J × J) → K) where
  toFun V i := V i.1 i.2
  invFun v := Matrix.of fun i j => v (i, j)
  left_inv V := by ext i j; rfl
  right_inv v := by funext i; cases i; rfl
  map_add' V W := rfl
  map_smul' c V := rfl

private theorem pow_mulLeft_apply (A V : Matrix J J K) (m : ℕ) :
    ((LinearMap.mulLeft K A : Module.End K (Matrix J J K)) ^ m) V = A ^ m * V := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulLeft_apply, pow_succ',
      Matrix.mul_assoc]

private theorem pow_mulRight_apply (A V : Matrix J J K) (m : ℕ) :
    ((LinearMap.mulRight K A : Module.End K (Matrix J J K)) ^ m) V = V * A ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, LinearMap.mulRight_apply, pow_succ,
      Matrix.mul_assoc]

private theorem shifted_commutator_pow_apply (M V : Matrix J J K) (a b : K) (n : ℕ) :
    (((eulerCommutatorMatrix M - (a - b) • 1) ^ n) *ᵥ flattenMatrix V) =
      flattenMatrix (((LinearMap.mulLeft K (M - a • 1) +
        LinearMap.mulRight K (b • 1 - M)) : Module.End K (Matrix J J K)) ^ n $ V) := by
  let e := Matrix.toLinAlgEquiv' (R := K) (n := J × J)
  let f := flattenMatrix (K := K) (J := J)
  let L : Module.End K (Matrix J J K) :=
    LinearMap.mulLeft K (M - a • 1) + LinearMap.mulRight K (b • 1 - M)
  have hL : e (eulerCommutatorMatrix M - (a - b) • 1) = f.conjRingEquiv L := by
    apply LinearMap.ext
    intro v
    funext i
    let W := f.symm v
    have hv : f W = v := f.apply_symm_apply _
    rw [← hv]
    have hR : (f.conjRingEquiv L) (f W) i = (L W) i.1 i.2 := by
      change f (L (f.symm (f W))) i = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [hR]
    simp only [map_sub, map_smul, map_one, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, Matrix.toLinAlgEquiv'_apply]
    change (eulerCommutatorMatrix M *ᵥ fun j : J × J => W j.1 j.2) i -
      (a - b) * W i.1 i.2 = (L W) i.1 i.2
    rw [eulerCommutatorMatrix_mulVec]
    simp only [L, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_smul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change e ((eulerCommutatorMatrix M - (a - b) • 1) ^ n) (f V) = f ((L ^ n) V)
  rw [map_pow, hL, ← map_pow f.conjRingEquiv]
  change f ((L ^ n) (f.symm (f V))) = f ((L ^ n) V)
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1300000 in
/-- The commutator of a split residue is split and each of its roots is the
difference of two residue roots. The proof uses the primary projectors on both
sides of a matrix. -/
theorem eulerCommutatorMatrix_splits_and_root_differences (M : Matrix J J K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) :
    (eulerCommutatorMatrix M).charpoly.Splits (RingHom.id K) ∧
      ∀ c ∈ (eulerCommutatorMatrix M).charpoly.roots,
        ∃ a ∈ M.charpoly.roots, ∃ b ∈ M.charpoly.roots, c = a - b := by
  classical
  let s := M.charpoly.roots.toFinset
  let m (a : s) := M.charpoly.roots.count (a : K)
  let f (z : s × s) : K[X] := (X - C ((z.1 : K) - (z.2 : K))) ^ (m z.1 + m z.2)
  let q := ∏ z : s × s, f z
  let T := eulerCommutatorMatrix M
  obtain ⟨P, hP, hPrimary⟩ := exists_matrixSpectralProjectors_of_splits M hSplit
  have hPart (a b : s) (V : Matrix J J K) :
      ((T - ((a : K) - (b : K)) • 1) ^ (m a + m b)) *ᵥ
        flattenMatrix (P a * V * P b) = 0 := by
    rw [shifted_commutator_pow_apply]
    let A : Matrix J J K := M - (a : K) • 1
    let B : Matrix J J K := (b : K) • 1 - M
    let L : Module.End K (Matrix J J K) := LinearMap.mulLeft K A
    let R : Module.End K (Matrix J J K) := LinearMap.mulRight K B
    let W := P a * V * P b
    change flattenMatrix (((L + R) ^ (m a + m b)) W) = 0
    have hL : (L ^ m a) W = 0 := by
      change ((LinearMap.mulLeft K A : Module.End K (Matrix J J K)) ^ m a) W = 0
      rw [pow_mulLeft_apply, show W = P a * V * P b from rfl, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, (hPrimary a).2.2, Matrix.zero_mul, Matrix.zero_mul]
    have hR : (R ^ m b) W = 0 := by
      have hPb : P b * (M - (b : K) • 1) ^ m b = 0 := by
        rw [← ((hPrimary b).2.1.pow_left (m b)).eq]
        exact (hPrimary b).2.2
      change ((LinearMap.mulRight K B : Module.End K (Matrix J J K)) ^ m b) W = 0
      have hNeg : B = (-1 : K) • (M - (b : K) • 1) := by
        rw [neg_one_smul, neg_sub]
      rw [pow_mulRight_apply, hNeg, _root_.smul_pow, show W = P a * V * P b from rfl, Matrix.mul_smul,
        Matrix.mul_assoc, hPb, Matrix.mul_zero, smul_zero]
    have hComm : Commute L R := by
      apply LinearMap.ext
      intro V
      simp [L, R, Module.End.mul_apply, Matrix.mul_assoc]
    have hBoth :
        W ∈ L.genEigenspace 0 (m a) ⊓ R.genEigenspace 0 (m b) := by
      refine ⟨Module.End.mem_genEigenspace_nat.mpr ?_, Module.End.mem_genEigenspace_nat.mpr ?_⟩
      · simpa only [zero_smul, sub_zero] using hL
      · simpa only [zero_smul, sub_zero] using hR
    have hSum := Module.End.genEigenspace_inf_le_add L R 0 0 (m a) (m b) hComm hBoth
    rw [zero_add, ← Nat.cast_add] at hSum
    have hZ := LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp hSum)
    rw [zero_smul, sub_zero] at hZ
    rw [hZ, map_zero]
  have hEval (a b : s) (V : Matrix J J K) :
      aeval T q *ᵥ flattenMatrix (P a * V * P b) = 0 := by
    rw [show q = (∏ z ∈ (univ : Finset (s × s)).erase (a, b), f z) * f (a, b) from
      (Finset.prod_erase_mul _ _ (mem_univ (a, b))).symm,
      map_mul, ← Matrix.mulVec_mulVec]
    have hf : aeval T (f (a, b)) = (T - ((a : K) - (b : K)) • 1) ^ (m a + m b) := by
      simp only [f, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_smul]
    rw [hf, hPart, Matrix.mulVec_zero]
  have hAnn : aeval T q = 0 := by
    apply (Matrix.toLinAlgEquiv' (R := K) (n := J × J)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro v
    obtain ⟨V, rfl⟩ := (flattenMatrix (K := K) (J := J)).surjective v
    have hV : (∑ a : s, ∑ b : s, P a * V * P b) = V := by
      calc
        _ = ∑ a : s, P a * V := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Matrix.mul_sum, hP, Matrix.mul_one]
        _ = _ := by rw [← Matrix.sum_mul, hP, Matrix.one_mul]
    let F : Matrix J J K →ₗ[K] ((J × J) → K) :=
      ((Matrix.toLinAlgEquiv' (R := K) (n := J × J)) (aeval T q)).comp flattenMatrix.toLinearMap
    change F V = 0
    rw [← hV, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => hEval a b V
  have hq₀ : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _)
  have hqSplit : q.Splits (RingHom.id K) := by
    apply Polynomial.splits_prod
    intro z _
    exact Polynomial.splits_pow (RingHom.id K) (Polynomial.splits_X_sub_C _) _
  refine ⟨matrix_charpoly_splits_of_split_annihilator T hq₀ hAnn hqSplit, ?_⟩
  intro c hc
  have hqc := eval_eq_zero_of_mem_charpoly_roots_of_matrix_aeval_eq_zero T hAnn hc
  change (∏ z : s × s, f z).eval c = 0 at hqc
  rw [Polynomial.eval_prod] at hqc
  obtain ⟨⟨a, b⟩, _, hab⟩ := Finset.prod_eq_zero_iff.mp hqc
  simp only [f, eval_pow, eval_sub, eval_X, eval_C] at hab
  exact ⟨a, Multiset.mem_toFinset.mp a.property, b, Multiset.mem_toFinset.mp b.property,
    sub_eq_zero.mp (pow_eq_zero_iff'.mp hab).1⟩

end EValuesFactorization
