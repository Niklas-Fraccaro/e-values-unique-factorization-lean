import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Hom

/-! A matrix linear functional defines a polynomial coordinate over every coefficient algebra. -/

noncomputable section

open scoped Matrix

namespace EValuesFactorization

variable {k A J ι : Type*} [Field k] [CommRing A] [CommRing J] [Algebra k A] [Algebra k J]
  [Fintype ι] [DecidableEq ι]

/-- Evaluate a fixed matrix linear functional using its coefficients in the
standard matrix basis. -/
def matrixLinearCoordinate (ℓ : Matrix ι ι k →ₗ[k] k) (M : Matrix ι ι A) : A :=
  ∑ ij : ι × ι, algebraMap k A (ℓ (Matrix.stdBasisMatrix ij.1 ij.2 (1 : k))) * M ij.1 ij.2

theorem matrixLinearCoordinate_algHom (ℓ : Matrix ι ι k →ₗ[k] k)
    (M : Matrix ι ι A) (f : A →ₐ[k] J) :
    f (matrixLinearCoordinate ℓ M) = matrixLinearCoordinate ℓ (M.map f) := by
  simp only [matrixLinearCoordinate, map_sum, map_mul, AlgHom.commutes, Matrix.map_apply]

@[simp] theorem matrixLinearCoordinate_self (ℓ : Matrix ι ι k →ₗ[k] k) (M : Matrix ι ι k) :
    matrixLinearCoordinate ℓ M = ℓ M := by
  have hM : (∑ ij : ι × ι, M ij.1 ij.2 • Matrix.stdBasisMatrix ij.1 ij.2 (1 : k)) = M := by
    calc
      _ = ∑ ij : ι × ι, Matrix.stdBasisMatrix ij.1 ij.2 (M ij.1 ij.2) := by
        apply Finset.sum_congr rfl
        intro ij _
        ext i j : 1
        by_cases h : i = ij.1 ∧ j = ij.2 <;> simp [Matrix.stdBasisMatrix, h]
      _ = M := by simpa only [← Finset.sum_product'] using (Matrix.matrix_eq_sum_stdBasisMatrix M).symm
  have hScalar (x : k) : algebraMap k k x = x := rfl
  conv_rhs => rw [← hM, map_sum]
  simp only [matrixLinearCoordinate, hScalar, map_smul, smul_eq_mul, mul_comm]

end EValuesFactorization
