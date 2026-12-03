import EValuesFactorization.WeylFourier

/-! Translation of the Borel coordinate becomes a linear exponential
twist under the actual Weyl Fourier automorphism. -/

noncomputable section

namespace EValuesFactorization.WeylAlgebra

variable (K : Type*) [CommRing K]

/-- Rewrite the Borel coordinate as the translated variable plus its center. -/
def translateCoordinate (a : K) : WeylAlgebra K →ₐ[K] WeylAlgebra K :=
  lift K (z K + algebraMap K (WeylAlgebra K) a) (differentiation K) (by
    rw [mul_add, add_mul, partial_mul_z, ← Algebra.commutes a (differentiation K)]
    abel)

/-- Conjugate differentiation by a formal exponential of slope `a`. -/
def shiftDerivative (a : K) : WeylAlgebra K →ₐ[K] WeylAlgebra K :=
  lift K (z K) (differentiation K + algebraMap K (WeylAlgebra K) a) (by
    rw [mul_add, add_mul, partial_mul_z, Algebra.commutes a (z K)]
    abel)

@[simp] theorem translateCoordinate_z (a : K) :
    translateCoordinate K a (z K) = z K + algebraMap K (WeylAlgebra K) a := by
  simp [translateCoordinate]

@[simp] theorem translateCoordinate_derivative (a : K) :
    translateCoordinate K a (differentiation K) = differentiation K := by simp [translateCoordinate]

@[simp] theorem shiftDerivative_z (a : K) : shiftDerivative K a (z K) = z K := by simp [shiftDerivative]

@[simp] theorem shiftDerivative_derivative (a : K) :
    shiftDerivative K a (differentiation K) = differentiation K + algebraMap K (WeylAlgebra K) a := by
  simp [shiftDerivative]

@[simp] theorem fourier_symm_z : (fourier K).symm (z K) = differentiation K := by
  apply (fourier K).injective
  simp

@[simp] theorem fourier_symm_derivative : (fourier K).symm (differentiation K) = -z K := by
  apply (fourier K).injective
  simp

/-- Translating the exact source to a finite point and then applying inverse
Fourier agrees with removing the matching linear exponential phase. -/
theorem fourier_symm_comp_translateCoordinate (a : K) :
    (fourier K).symm.toAlgHom.comp (translateCoordinate K a) =
      (shiftDerivative K a).comp (fourier K).symm.toAlgHom := by
  apply hom_ext K <;> simp

end EValuesFactorization.WeylAlgebra
