import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul

/-! Scalar extension of coordinate forms gives regular conjugation matrices. -/

noncomputable section

open scoped BigOperators Matrix

namespace EValuesFactorization

variable {k A B ι μ : Type*} [Field k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Fintype ι] [DecidableEq ι]

/-- Evaluate a fixed linear coordinate form on a matrix with coefficients
in a commutative extension algebra. -/
def matrixCoordinateScalarExtension (c : Matrix ι ι k →ₗ[k] k) (X : Matrix ι ι A) : A :=
  ∑ i, ∑ j, algebraMap k A (c (Matrix.stdBasisMatrix i j 1)) * X i j

theorem matrixCoordinateScalarExtension_map (c : Matrix ι ι k →ₗ[k] k)
    (p : A →ₐ[k] B) (X : Matrix ι ι A) :
    p (matrixCoordinateScalarExtension c X) = matrixCoordinateScalarExtension c (X.map p) := by
  simp only [matrixCoordinateScalarExtension, map_sum, map_mul, AlgHom.commutes, Matrix.map_apply]

theorem matrixCoordinateScalarExtension_base (c : Matrix ι ι k →ₗ[k] k) (X : Matrix ι ι k) :
    matrixCoordinateScalarExtension c X = c X := by
  have h := congrArg c (Matrix.matrix_eq_sum_stdBasisMatrix X)
  simp only [map_sum] at h
  rw [h]
  simp only [matrixCoordinateScalarExtension, Algebra.id.map_eq_id, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.stdBasisMatrix i j (X i j) = X i j • Matrix.stdBasisMatrix i j (1 : k) by
      rw [Matrix.smul_stdBasisMatrix, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul, mul_comm]

/-- Conjugate each original matrix vector, and read its coefficients using
the same coordinate forms over the coefficient algebra. -/
def conjugationCoordinateMatrix (c : μ → Matrix ι ι k →ₗ[k] k) (v : μ → Matrix ι ι k)
    (U : (Matrix ι ι A)ˣ) : Matrix μ μ A := fun i j =>
  matrixCoordinateScalarExtension (c i) (U.val * (v j).map (algebraMap k A) * U.inv)

/-- The regular conjugation coordinates commute with every scalar specialization. -/
theorem conjugationCoordinateMatrix_map (c : μ → Matrix ι ι k →ₗ[k] k)
    (v : μ → Matrix ι ι k) (p : A →ₐ[k] B) (U : (Matrix ι ι A)ˣ) :
    (conjugationCoordinateMatrix c v U).map p =
      conjugationCoordinateMatrix c v (Units.map p.toRingHom.mapMatrix.toMonoidHom U) := by
  apply Matrix.ext
  intro i j
  let e := p.toRingHom.mapMatrix (m := ι)
  change p (matrixCoordinateScalarExtension (c i) (U.val * (v j).map (algebraMap k A) * U.inv)) =
    matrixCoordinateScalarExtension (c i) (e U.val * (v j).map (algebraMap k B) * e U.inv)
  rw [matrixCoordinateScalarExtension_map]
  change matrixCoordinateScalarExtension (c i) (e (U.val * (v j).map (algebraMap k A) * U.inv)) = _
  have hBase : e ((v j).map (algebraMap k A)) = (v j).map (algebraMap k B) :=
    Matrix.ext fun i l => p.commutes (v j i l)
  rw [map_mul e, map_mul e, hBase]

theorem conjugationCoordinateMatrix_base (c : μ → Matrix ι ι k →ₗ[k] k)
    (v : μ → Matrix ι ι k) (U : (Matrix ι ι k)ˣ) (i j : μ) :
    conjugationCoordinateMatrix c v U i j = c i (U.val * v j * U.inv) := by
  change matrixCoordinateScalarExtension (c i) (U.val * (v j).map (algebraMap k k) * U.inv) = _
  rw [matrixCoordinateScalarExtension_base]
  congr 2

end EValuesFactorization
