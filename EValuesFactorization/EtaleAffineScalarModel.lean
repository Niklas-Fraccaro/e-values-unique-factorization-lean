import EValuesFactorization.EtaleCountableCurves
import EValuesFactorization.EtaleGeometricSplitDescent
import EValuesFactorization.PolynomialTensorRight

/-! Finite étale algebras over the affine line over a countable field. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped TensorProduct

local instance (priority := 100) affineTensorRightAlgebra
    {k E A : Type} [Field k] [Field E] [Algebra k E] [CommRing A] [Algebra k A] :
    Algebra A (E ⊗[k] A) := Algebra.TensorProduct.rightAlgebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 2150000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Over a countable field of characteristic zero, the affine line's finite
étale algebras come from their fibers at any rational point. -/
theorem finiteEtale_scalarModel_of_equivAffineLine
    {k A D : Type} [Field k] [CharZero k] [Countable k] [CommRing A] [Algebra k A]
    [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    (eA : A ≃ₐ[k] k[X]) (r : A →ₐ[k] k) :
    letI : Algebra A k := r.toRingHom.toAlgebra
    Module.Finite k (k ⊗[A] D) ∧ Algebra.Etale k (k ⊗[A] D) ∧
      Nonempty (A ⊗[k] (k ⊗[A] D) ≃ₐ[A] D) := by
  let E := AlgebraicClosure k
  letI : Countable E := algebraicClosure_countable k
  letI : IsGalois k E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  letI : Algebra.FiniteType k A := Algebra.FiniteType.equiv inferInstance eA.symm
  letI : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  letI : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T := E ⊗[k] A
  let B := T ⊗[A] D
  let P := E[X]
  let eT : T ≃ₐ[E] P :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) eA).trans
      (polynomialTensorRightEquiv.trans (Polynomial.mapAlgEquiv (Algebra.TensorProduct.rid k E E)))
  letI : IsDomain T := Function.Injective.isDomain eT eT.injective
  letI : Algebra P T := eT.symm.toRingHom.toAlgebra
  letI : Algebra P B := ((algebraMap T B).comp (algebraMap P T)).toAlgebra
  letI : IsScalarTower P T B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ePT : P ≃ₐ[P] T := AlgEquiv.ofRingEquiv (f := eT.symm.toRingEquiv) fun _ => rfl
  letI : IsLocalization.Away (1 : P) T :=
    IsLocalization.away_of_isUnit_of_bijective T isUnit_one ePT.bijective
  letI : Algebra.Etale P T := Algebra.Etale.of_isLocalization_Away (1 : P)
  letI : Algebra.Etale P B := Algebra.Etale.comp P T B
  letI : Module.Finite P T := Module.Finite.of_surjective ePT.toLinearMap ePT.surjective
  letI : Module.Finite P B := Module.Finite.trans (R := P) T B
  obtain ⟨I, hI, ⟨eP⟩⟩ := finiteEtale_affineLine_split_of_countable (K := E) B
  letI : Finite I := hI
  let e : B ≃ₐ[P] (I → T) := eP.trans (AlgEquiv.piCongrRight fun _ : I => ePT)
  let e' : B ≃ₐ[T] (I → T) :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun t => by
      obtain ⟨a, rfl⟩ := ePT.surjective t
      change e (algebraMap T B (algebraMap P T a)) = algebraMap T (I → T) (algebraMap P T a)
      rw [← IsScalarTower.algebraMap_apply P T B, ← IsScalarTower.algebraMap_apply P T (I → T)]
      exact e.commutes a
  letI : Algebra A k := r.toRingHom.toAlgebra
  exact ⟨inferInstance, inferInstance, nonempty_scalarModelFromFiber_of_geometric_split (E := E) r e'⟩

/-- The scalar model of a finite étale algebra over the affine line
can be computed at the origin. -/
theorem finiteEtale_affineLine_scalarModel_of_countable
    {k : Type} [Field k] [CharZero k] [Countable k] (D : Type) [CommRing D]
    [Algebra k[X] D] [Module.Finite k[X] D] [Algebra.Etale k[X] D] :
    letI : Algebra k[X] k := (aeval (0 : k)).toRingHom.toAlgebra
    Module.Finite k (k ⊗[k[X]] D) ∧ Algebra.Etale k (k ⊗[k[X]] D) ∧
      Nonempty (k[X] ⊗[k] (k ⊗[k[X]] D) ≃ₐ[k[X]] D) :=
  finiteEtale_scalarModel_of_equivAffineLine (AlgEquiv.refl : k[X] ≃ₐ[k] k[X]) (aeval (0 : k))

end

end EValuesFactorization
