import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Tower

/-! A split annihilator detects all characteristic roots, including after coefficient extension. -/

noncomputable section

open Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem det_scalar_sub_eq_eval_charpoly (M : Matrix ι ι K) (a : K) :
    (Matrix.scalar ι a - M).det = M.charpoly.eval a := by
  change _ = evalRingHom a (Matrix.det M.charmatrix)
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  change ((Matrix.scalar ι a - M) i j) = evalRingHom a (M.charmatrix i j)
  rw [Matrix.charmatrix_apply]
  by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, h]

/-- Every characteristic root vanishes under any annihilating polynomial. -/
theorem eval_eq_zero_of_mem_charpoly_roots_of_matrix_aeval_eq_zero (M : Matrix ι ι K)
    {q : K[X]} (hq : aeval M q = 0) {a : K} (ha : a ∈ M.charpoly.roots) :
    q.eval a = 0 := by
  have hdet : (Matrix.scalar ι a - M).det = 0 := by
    rw [det_scalar_sub_eq_eval_charpoly]
    exact (mem_roots M.charpoly_monic.ne_zero).mp ha
  by_contra hn
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := a)
  have hEq : -algebraMap K (Matrix ι ι K) (q.eval a) =
      (M - Matrix.scalar ι a) * aeval M s := by
    have h := congrArg (aeval M) hs
    rw [map_sub, aeval_C, hq, zero_sub, map_mul, map_sub, aeval_X, aeval_C] at h
    exact h
  have hu : IsUnit (-algebraMap K (Matrix ι ι K) (q.eval a)) :=
    ((isUnit_iff_ne_zero.mpr hn).map (algebraMap K (Matrix ι ι K))).neg
  have hProd : IsUnit ((M - Matrix.scalar ι a) * aeval M s) := hEq ▸ hu
  have hDetProd := (Matrix.isUnit_iff_isUnit_det _).mp hProd
  rw [Matrix.det_mul] at hDetProd
  have hUnitDet : IsUnit (M - Matrix.scalar ι a).det :=
    isUnit_of_mul_isUnit_left hDetProd
  rw [← neg_sub, Matrix.det_neg, hdet, mul_zero] at hUnitDet
  exact not_isUnit_zero hUnitDet

/-- If a nonzero split polynomial annihilates the matrix, the characteristic
polynomial splits over the same field. -/
theorem matrix_charpoly_splits_of_split_annihilator (M : Matrix ι ι K)
    {q : K[X]} (hq₀ : q ≠ 0) (hq : aeval M q = 0) (hSplit : q.Splits (RingHom.id K)) :
    M.charpoly.Splits (RingHom.id K) := by
  let L := AlgebraicClosure K
  let f : K →ₐ[K] L := Algebra.ofId K L
  let N := (f.mapMatrix (m := ι)) M
  have hN : aeval N (q.map (algebraMap K L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap L, Polynomial.aeval_algHom_apply f.mapMatrix,
      hq, map_zero]
  apply Polynomial.splits_id_of_splits (algebraMap K L)
    (IsAlgClosed.splits_codomain M.charpoly)
  intro a ha
  have haN : a ∈ N.charpoly.roots := by
    change a ∈ (M.map (algebraMap K L)).charpoly.roots
    rw [Matrix.charpoly_map]
    exact ha
  have haq : a ∈ (q.map (algebraMap K L)).roots :=
    (mem_roots (Polynomial.map_ne_zero hq₀)).mpr
      (eval_eq_zero_of_mem_charpoly_roots_of_matrix_aeval_eq_zero N hN haN)
  rw [Polynomial.roots_map (algebraMap K L) hSplit] at haq
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp haq
  exact ⟨b, hb⟩

end EValuesFactorization
