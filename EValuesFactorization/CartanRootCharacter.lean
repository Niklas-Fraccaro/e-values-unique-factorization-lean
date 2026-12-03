import EValuesFactorization.CartanCorootPairing
import Mathlib.Algebra.Lie.Subalgebra

/-! A root in a faithful diagonal matrix realization is a difference of literal torus weights. -/

noncomputable section

namespace EValuesFactorization

open LieAlgebra WideE
open scoped Matrix

variable {k L ι W : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]
  [AddCommGroup W]

/-- A nonzero entry of a matrix eigenvector reads its weight as the
difference of the two diagonal weights at that entry. -/
theorem diagonalWeightDifference_apply_of_bracket_entry
    (d : ι → W) (q : W →+ k) (X : Matrix ι ι k) (a : k)
    (hX : ⁅Matrix.diagonal (fun i => q (d i)), X⁆ = a • X)
    (i j : ι) (hij : X i j ≠ 0) :
    q (d i - d j) = a := by
  have h := congrArg (fun A : Matrix ι ι k => A i j) hX
  change (⁅Matrix.diagonal (fun i => q (d i)), X⁆ : Matrix ι ι k) i j = (a • X) i j at h
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, mul_comm (X i j) (q (d j)), ← sub_mul] at h
  rw [map_sub]
  exact mul_right_cancel₀ hij h

/-- In the actual diagonal Cartan torus, a nonzero entry of a root matrix
selects two weights whose difference restricts to that root. -/
theorem exists_diagonalWeightDifference_of_rootDirection
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (C : LieSubalgebra k L)
    (d : ι → W) (q : C → W →+ k)
    (hDiag : ∀ z : C, ρ z.val = Matrix.diagonal (fun i => q z (d i)))
    (α : C → k) (X : L) (hX : ρ X ≠ 0)
    (hRoot : ∀ z : C, ⁅z.val, X⁆ = α z • X) :
    ∃ i j : ι, ∀ z : C, q z (d i - d j) = α z := by
  have hEntry : ∃ i j, ρ X i j ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hEntry
  refine ⟨i, j, fun z => ?_⟩
  have hLie : ⁅ρ z.val, ρ X⁆ = α z • ρ X := by
    rw [← ρ.map_lie, hRoot]
    exact ρ.toLinearMap.map_smul (α z) X
  rw [hDiag] at hLie
  exact diagonalWeightDifference_apply_of_bracket_entry d (q z) (ρ X) (α z) hLie i j hij

/-- The selected difference is a character of the literal torus. -/
theorem exists_diagonalWeightCharacter_of_rootDirection
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (C : LieSubalgebra k L)
    (d : ι → W) (q : C → W →+ k)
    (hDiag : ∀ z : C, ρ z.val = Matrix.diagonal (fun i => q z (d i)))
    (α : C → k) (X : L) (hX : ρ X ≠ 0)
    (hRoot : ∀ z : C, ⁅z.val, X⁆ = α z • X) :
    ∃ a : diagonalCharacterLattice d, ∀ z : C, q z a.val = α z := by
  obtain ⟨i, j, h⟩ := exists_diagonalWeightDifference_of_rootDirection ρ C d q hDiag α X hX hRoot
  exact ⟨diagonalCharacter d i - diagonalCharacter d j, h⟩

end EValuesFactorization
