import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.KernelTorsorProduct
import EValuesFactorization.UnitriangularPolynomialCoordinates
import EValuesFactorization.UnitriangularTorsorSections
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Polynomial unitriangular fibers preserve factoriality of a covered quotient. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct
universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k R A S H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R]
  [CommRing A] [IsDomain A] [Algebra k A]
  [CommRing S] [IsDomain S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
  [CommRing H] [HopfAlgebra k H]

/-- Tensor factoriality of a quotient stage passes to a torsor under its
actual unitriangular identity fiber. -/
theorem uniqueFactorizationMonoid_tensor_of_unitriangularTorsor
    (T : AffineHopfTorsor k A S H) {n : ℕ} (P : UnitriangularHopfPresentation k H n)
    (h : UniqueFactorizationMonoid (R ⊗[k] A)) : UniqueFactorizationMonoid (R ⊗[k] S) := by
  letI : Algebra.FiniteType k H := T.group_finiteType
  letI := hopfCotangent_finiteDimensional k H
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  letI : FiniteDimensional k (hopfInvariantDerivations k H) :=
    FiniteDimensional.of_surjective E.toLinearMap E.surjective
  obtain ⟨σ⟩ := unitriangularTorsor_has_section T P
  let e : S ≃ₐ[k] A ⊗[k] H := (affineTorsorSectionProduct T σ).restrictScalars k
  let d := Module.finrank k (hopfInvariantDerivations k H)
  let q : MvPolynomial (Fin d) k ≃ₐ[k] H := P.logarithmPolynomialEquiv (Module.finBasis k _)
  let f : R ⊗[k] S ≃ₐ[k] (R ⊗[k] A) ⊗[k] MvPolynomial (Fin d) k :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[k] R)
      (e.trans (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) q.symm))).trans
      (Algebra.TensorProduct.assoc k R A (MvPolynomial (Fin d) k)).symm
  let g : R ⊗[k] S ≃ₐ[k] MvPolynomial (Fin d) (R ⊗[k] A) :=
    f.trans ((MvPolynomial.algebraTensorAlgEquiv k (R ⊗[k] A)).restrictScalars k)
  letI : UniqueFactorizationMonoid (R ⊗[k] A) := h
  exact g.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end

end EValuesFactorization
