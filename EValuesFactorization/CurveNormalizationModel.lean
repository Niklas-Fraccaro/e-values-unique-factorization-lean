import EValuesFactorization.LaurentScalarExtension
import EValuesFactorization.NormalPolynomialCharts
import EValuesFactorization.PolynomialTensorRight

/-! Integral closure on the affine and Laurent lines after a coefficient extension. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct

/-- Polynomial extension of the coefficients is scalar base change
along the polynomial ring. -/
def polynomialCoefficientBaseChangeEquiv
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] :
    letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
    (R[X] ⊗[R] S) ≃ₐ[R[X]] S[X] := by
  letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
  let e : (S ⊗[R] R[X]) ≃ₐ[S] S[X] :=
    polynomialTensorRightEquiv.trans (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid R S S))
  let f : (R[X] ⊗[R] S) ≃+* S[X] :=
    (Algebra.TensorProduct.comm R R[X] S).toRingEquiv.trans e.toRingEquiv
  have h : f.toRingHom.comp (algebraMap R[X] (R[X] ⊗[R] S)) =
      Polynomial.mapRingHom (algebraMap R S) := by
    apply Polynomial.ringHom_ext
    · intro a
      change e ((1 : S) ⊗ₜ[R] C a) = (C a).map (algebraMap R S)
      change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid R S S))
        (polynomialTensorRightEquiv ((1 : S) ⊗ₜ[R] C a)) = _
      rw [polynomialTensorRightEquiv_tmul_C]
      change (C ((1 : S) ⊗ₜ[R] a)).map (Algebra.TensorProduct.rid R S S).toRingHom = _
      rw [Polynomial.map_C, Polynomial.map_C]
      change C ((Algebra.TensorProduct.rid R S S) ((1 : S) ⊗ₜ[R] a)) = _
      rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
    · change e ((1 : S) ⊗ₜ[R] (X : R[X])) = (X : R[X]).map (algebraMap R S)
      change (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid R S S))
        (polynomialTensorRightEquiv ((1 : S) ⊗ₜ[R] (X : R[X]))) = _
      rw [polynomialTensorRightEquiv_one_tmul_X]
      exact (Polynomial.map_X _).trans (Polynomial.map_X _).symm
  exact AlgEquiv.ofRingEquiv (f := f) (RingHom.congr_fun h)

/-- A polynomial ring is integral over the original polynomial ring when
its coefficient extension is integral. -/
theorem isIntegral_polynomial_of_integralCoefficients
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
    Algebra.IsIntegral R[X] S[X] := by
  letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
  have hC (a : S) : IsIntegral R[X] (C a : S[X]) := by
    apply IsIntegral.map_of_comp_eq (C : R →+* R[X]) (C : S →+* S[X]) _
      (Algebra.IsIntegral.isIntegral (R := R) a)
    apply RingHom.ext
    intro r
    change (C r).map (algebraMap R S) = C (algebraMap R S r)
    rw [Polynomial.map_C]
  have hX : IsIntegral R[X] (X : S[X]) := by
    have h := isIntegral_algebraMap (A := S[X]) (x := (X : R[X]))
    change IsIntegral R[X] ((X : R[X]).map (algebraMap R S)) at h
    rwa [Polynomial.map_X] at h
  constructor
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (hC a).mul (hX.pow n)

/-- Given the common fraction field, the polynomial extension of a normal
integral coefficient model is the normalization over the polynomial base. -/
theorem isIntegralClosure_polynomial_of_integralCoefficients
    {R S L : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [IsIntegrallyClosed S[X]] [Field L] [Algebra S[X] L] [IsFractionRing S[X] L] :
    letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
    letI : Algebra R[X] L := ((algebraMap S[X] L).comp (algebraMap R[X] S[X])).toAlgebra
    IsIntegralClosure S[X] R[X] L := by
  letI : Algebra R[X] S[X] := (Polynomial.mapRingHom (algebraMap R S)).toAlgebra
  letI : Algebra R[X] L := ((algebraMap S[X] L).comp (algebraMap R[X] S[X])).toAlgebra
  letI : IsScalarTower R[X] S[X] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsIntegral R[X] S[X] := isIntegral_polynomial_of_integralCoefficients
  refine ⟨IsFractionRing.injective S[X] L, ?_⟩
  intro x
  constructor
  · intro hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := S[X]))
  · rintro ⟨a, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := R[X]) a).map (IsScalarTower.toAlgHom R[X] S[X] L)

end

end EValuesFactorization
