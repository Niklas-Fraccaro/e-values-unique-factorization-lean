import EValuesFactorization.GenericFiberNormalization
import EValuesFactorization.KummerCoverKernelFrame
import EValuesFactorization.LaurentScalarExtension
import EValuesFactorization.PolynomialTensorRight

/-! Coefficient localization on the affine and Laurent lines produces a PID. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct nonZeroDivisors

/-- Localizing the coefficients of the affine line gives the polynomial ring
over the coefficient fraction field. -/
def affineCoefficientLocalizationEquiv (R : Type) [CommRing R] [IsDomain R] :
    (FractionRing R ⊗[R] R[X]) ≃ₐ[FractionRing R] (FractionRing R)[X] :=
  polynomialTensorRightEquiv.trans
    (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid R (FractionRing R) (FractionRing R)))

/-- The affine coefficient localization is a principal ideal ring. -/
theorem affineCoefficientLocalization_isPrincipalIdealRing (R : Type) [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing (FractionRing R ⊗[R] R[X]) :=
  IsPrincipalIdealRing.of_surjective (affineCoefficientLocalizationEquiv R).symm.toRingEquiv.toRingHom
    (affineCoefficientLocalizationEquiv R).symm.surjective

/-- The Laurent coefficient localization is a principal ideal ring. -/
theorem laurentCoefficientLocalization_isPrincipalIdealRing (R : Type) [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing (FractionRing R ⊗[R] LaurentPolynomial R) := by
  let K := FractionRing R
  letI : Algebra (LaurentPolynomial R) (LaurentPolynomial K) := WideE.laurentCoefficientAlgebra R K
  letI : Algebra (LaurentPolynomial R) (K ⊗[R] LaurentPolynomial R) := Algebra.TensorProduct.rightAlgebra
  letI : IsPrincipalIdealRing (LaurentPolynomial K) := laurentPolynomial_isPrincipalIdealRing K
  let e := laurentScalarExtension (k := R) (E := K)
  exact IsPrincipalIdealRing.of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective

end

end EValuesFactorization
