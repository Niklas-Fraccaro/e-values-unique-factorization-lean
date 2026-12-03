import EValuesFactorization.FiniteLatticeAlgebraExtension
import EValuesFactorization.FinitePolynomialCoefficientExtension
import EValuesFactorization.LaurentLattice
import EValuesFactorization.LocalizedFactorial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Finite character enlargement on the polynomial coordinates of the big cell. -/

noncomputable section

namespace EValuesFactorization

variable {k G H σ τ : Type*} [Field k] [AddCommGroup G] [AddCommGroup H]

/-- In polynomial coordinates on the two unipotent factors, the character
enlargement changes the coefficients by the homomorphism of torus coordinate rings. -/
def latticeBigCellMap (i : G →+ H) :
    MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k G)) →+*
      MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H)) :=
  MvPolynomial.map (MvPolynomial.map (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom)

/-- The extended big-cell coordinates are finite over the original chart. -/
theorem finite_latticeBigCellMap (i : G →+ H) (hi : Function.Injective i) [Finite (H ⧸ i.range)] :
    letI := (latticeBigCellMap (k := k) (σ := σ) (τ := τ) i).toAlgebra
    Module.Finite (MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k G)))
      (MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H))) := by
  let R := AddMonoidAlgebra k G
  let S := AddMonoidAlgebra k H
  let f := (AddMonoidAlgebra.mapDomainAlgHom k k i).toRingHom
  letI : Algebra R S := f.toAlgebra
  letI : Module.Finite R S := finite_addMonoidAlgebra_of_finite_latticeQuotient i hi
  letI : Algebra (MvPolynomial τ R) (MvPolynomial τ S) := (MvPolynomial.map f).toAlgebra
  letI : Module.Finite (MvPolynomial τ R) (MvPolynomial τ S) :=
    finite_mvPolynomial_of_finite_coefficients τ
  exact finite_mvPolynomial_of_finite_coefficients σ

/-- The enlarged chart with a free character lattice is normal. -/
theorem isIntegrallyClosed_latticeBigCell {η : Type*} (b : Basis η ℤ H) :
    IsIntegrallyClosed (MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H))) := by
  let e : AddMonoidAlgebra k H ≃ₐ[k] LaurentLattice η k :=
    AddMonoidAlgebra.domCongr k k b.repr.toAddEquiv
  let E := MvPolynomial.mapAlgEquiv σ (MvPolynomial.mapAlgEquiv τ e)
  letI : UniqueFactorizationMonoid (LaurentLattice η k) :=
    uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators η k)
  letI : IsDomain (MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H))) :=
    MulEquiv.isDomain _ E.toMulEquiv
  letI : UniqueFactorizationMonoid (MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H))) :=
    MulEquiv.uniqueFactorizationMonoid
      (α := MvPolynomial σ (MvPolynomial τ (LaurentLattice η k)))
      (β := MvPolynomial σ (MvPolynomial τ (AddMonoidAlgebra k H)))
      E.symm.toMulEquiv inferInstance
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end EValuesFactorization
