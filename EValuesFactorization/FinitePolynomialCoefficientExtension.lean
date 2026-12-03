import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Finite

/-! Polynomial coordinates preserve finite extensions of the coefficient algebra. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

/-- Polynomial coordinates over a finite coefficient extension are finite
over the same polynomial coordinates over the original ring. -/
theorem finite_mvPolynomial_of_finite_coefficients
    (σ : Type*) {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    letI : Algebra (MvPolynomial σ R) (MvPolynomial σ S) :=
      (MvPolynomial.map (algebraMap R S)).toAlgebra
    Module.Finite (MvPolynomial σ R) (MvPolynomial σ S) := by
  let P := MvPolynomial σ R
  let T := MvPolynomial σ S
  letI : Algebra P T := (MvPolynomial.map (algebraMap R S)).toAlgebra
  let e : P ⊗[R] S ≃ₐ[R] T :=
    (Algebra.TensorProduct.comm R P S).trans
      ((MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S).restrictScalars R)
  let eP : P ⊗[R] S ≃ₐ[P] T :=
    { e.toRingEquiv with
      commutes' := fun p => by
        change MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S ((1 : S) ⊗ₜ[R] p) =
          MvPolynomial.map (algebraMap R S) p
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul] }
  exact Module.Finite.equiv eP.toLinearEquiv

end EValuesFactorization
