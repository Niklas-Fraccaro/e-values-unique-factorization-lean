import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Splits

/-! The characteristic polynomial of a commuting diagonal and nilpotent sum. -/

namespace EValuesFactorization

open Polynomial

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem det_one_sub_of_nilpotent (N : Matrix I I K) (hN : IsNilpotent N) :
    (1 - N).det = 1 := by
  have hChar : N.charpoly = X ^ Fintype.card I :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (N.isNilpotent_charpoly_sub_pow_of_isNilpotent hN))
  have hEval : N.charpoly.eval 1 = (1 - N).det := by
    change (evalRingHom 1) N.charmatrix.det = (1 - N).det
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    change (N.charmatrix i j).eval 1 = (1 - N) i j
    by_cases h : i = j
    · subst j
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne N i j h, Matrix.one_apply_ne h]
  rw [← hEval, hChar, eval_pow, eval_X, one_pow]

/-- Adding a commuting nilpotent matrix preserves the characteristic
polynomial of a diagonal matrix. -/
theorem charpoly_diagonal_add_of_commuting_nilpotent [Infinite K]
    (a : I → K) (N : Matrix I I K) (hN : IsNilpotent N)
    (hComm : Commute N (Matrix.diagonal a)) :
    (Matrix.diagonal a + N).charpoly = ∏ i, (X - C (a i)) := by
  classical
  have hNonzeroEntry (i j : I) (hij : N i j ≠ 0) : a i = a j := by
    have h := congrArg (fun M : Matrix I I K => M i j) hComm.eq
    change (N * Matrix.diagonal a) i j = (Matrix.diagonal a * N) i j at h
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (a i)] at h
    exact (mul_left_cancel₀ hij h).symm
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.finite_range a).infinite_compl.mono ?_
  intro x hx
  have hx' (i : I) : x - a i ≠ 0 :=
    sub_ne_zero.mpr fun h => hx ⟨i, h.symm⟩
  let D := Matrix.diagonal fun i => x - a i
  let E := Matrix.diagonal fun i => (x - a i)⁻¹
  have hDE : D * E = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.ext fun i j => by
      by_cases h : i = j
      · subst j
        simp [hx' i]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hEN : Commute E N := by
    apply Matrix.ext
    intro i j
    change (E * N) i j = (N * E) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : N i j = 0
    · rw [h, mul_zero, zero_mul]
    · rw [hNonzeroEntry i j h, mul_comm]
  have hFactor : D - N = D * (1 - E * N) := by
    rw [mul_sub, mul_one, ← mul_assoc, hDE, one_mul]
  have hEval : (Matrix.diagonal a + N).charpoly.eval x = (D - N).det := by
    change (evalRingHom x) (Matrix.diagonal a + N).charmatrix.det = (D - N).det
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    change ((Matrix.diagonal a + N).charmatrix i j).eval x = (D - N) i j
    by_cases h : i = j
    · subst j
      simp [D, Matrix.charmatrix_apply_eq, sub_sub]
    · simp [D, Matrix.charmatrix_apply_ne _ _ _ h, Matrix.diagonal_apply_ne _ h]
  change (Matrix.diagonal a + N).charpoly.eval x = (∏ i, (X - C (a i))).eval x
  rw [hEval, hFactor, Matrix.det_mul, det_one_sub_of_nilpotent _ (hEN.isNilpotent_mul_right hN),
    mul_one, Matrix.det_diagonal, eval_prod]
  simp

/-- A commuting nilpotent term leaves the rational spectrum of a
rational diagonal matrix unchanged. -/
theorem diagonal_add_nilpotent_split_rational_spectrum [CharZero K]
    (a : I → ℚ) (N : Matrix I I K) (hN : IsNilpotent N)
    (hComm : Commute N (Matrix.diagonal fun i => (a i : K))) :
    let M := Matrix.diagonal (fun i => (a i : K)) + N
    M.charpoly.Splits (RingHom.id K) ∧
      ∀ x ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = x := by
  dsimp only
  rw [charpoly_diagonal_add_of_commuting_nilpotent _ N hN hComm]
  refine ⟨splits_prod _ (fun _ _ => splits_X_sub_C _), ?_⟩
  intro x hx
  have h := (mem_roots'.mp hx).2
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  exact ⟨a i, (sub_eq_zero.mp (by simpa only [eval_sub, eval_X, eval_C] using hi)).symm⟩

end EValuesFactorization
