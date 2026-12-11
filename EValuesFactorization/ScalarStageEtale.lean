import EValuesFactorization.ActualStageBigCell
import EValuesFactorization.EtaleBigCellConstantUnits
import EValuesFactorization.EtaleGeometricSplitDescent

/-! Scalar descent for a finite polynomial and semisimple coordinate stage. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

/-- Every finite étale algebra over the base is the scalar extension of
a finite étale algebra over the coefficient field. -/
def HasScalarEtaleModels (K A : Type) [Field K] [CommRing A] [Algebra K A] : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D],
    ∃ (T : Type) (ring : CommRing T),
      letI : CommRing T := ring
      ∃ (scalars : Algebra K T),
        letI : Algebra K T := scalars
        Module.Finite K T ∧ Algebra.Etale K T ∧ Nonempty ((A ⊗[K] T) ≃ₐ[A] D)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Finite étale algebras descend to the scalar field when the geometric
base has a principal Laurent big cell, is factorial, and has constant units. -/
theorem finiteEtale_scalarModel_of_geometricBigCell
    {K Ω A D : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Countable Ω]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IsDomain (Ω ⊗[K] A)] [UniqueFactorizationMonoid (Ω ⊗[K] A)]
    [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D]
    (r : A →ₐ[K] K) (h : HasLaurentBigCell Ω (Ω ⊗[K] A))
    (hUnits : ∀ u : (Ω ⊗[K] A)ˣ, ∃ a : Ω, algebraMap Ω (Ω ⊗[K] A) a = (u : Ω ⊗[K] A)) :
    ∃ (T : Type) (ring : CommRing T),
      letI : CommRing T := ring
      ∃ (scalars : Algebra K T),
        letI : Algebra K T := scalars
        Module.Finite K T ∧ Algebra.Etale K T ∧ Nonempty ((A ⊗[K] T) ≃ₐ[A] D) := by
  let R := Ω ⊗[K] A
  letI : Algebra A R := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.FiniteType Ω R := Algebra.FiniteType.baseChange (R := K) Ω
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing Ω R
  letI : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  letI : Algebra K D := ((algebraMap A D).comp (algebraMap K A)).toAlgebra
  letI : IsScalarTower K A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ι, finite, ⟨e⟩⟩ := h.finiteEtale_split_of_constantUnits (D := R ⊗[A] D) hUnits
  letI : Fintype ι := finite
  letI : Algebra A K := r.toRingHom.toAlgebra
  let T := K ⊗[A] D
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
    nonempty_scalarModelFromFiber_of_geometric_split r e⟩

set_option maxHeartbeats 1300000 in
private theorem scalarEtaleModel_of_chart
    {k K A : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Countable K] [Algebra k K] [CommRing A] [Algebra k A]
    (g : GeometricallyFactorial k A) (ε : A →ₐ[k] k) :
    let R := K ⊗[k] A
    let Ω := AlgebraicClosure K
    let U := Ω ⊗[k] A
    HasLaurentBigCell Ω U →
    (∀ u : Uˣ, ∃ a : Ω, algebraMap Ω U a = (u : U)) →
      HasScalarEtaleModels K R := by
  intro R Ω U h hUnits D _ _ _ _
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  letI : Countable Ω := algebraicClosure_countable K
  letI : IsDomain A := g.domain
  letI : Algebra.FiniteType k A := g.finiteType
  letI : Algebra.FiniteType K R := Algebra.FiniteType.baseChange (R := k) K
  let q : Ω ⊗[K] R ≃ₐ[Ω] Ω ⊗[k] A := Algebra.TensorProduct.cancelBaseChange k K Ω Ω A
  letI : IsDomain (Ω ⊗[k] A) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (Ω ⊗[K] R) := Function.Injective.isDomain q.toRingHom q.injective
  letI : UniqueFactorizationMonoid (Ω ⊗[K] R) :=
    q.symm.toMulEquiv.uniqueFactorizationMonoid (g.factorial Ω)
  let r : R →ₐ[K] K := (Algebra.TensorProduct.rid k K K).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K K) ε)
  apply finiteEtale_scalarModel_of_geometricBigCell (D := D) r (h.of_equiv q.symm)
  intro u
  obtain ⟨a, ha⟩ := hUnits (Units.map q.toMonoidHom u)
  exact ⟨a, q.injective ((q.commutes a).trans ha)⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- A finite scalar stage of the polynomial and semisimple coordinates
has the scalar model given by its augmentation fiber. -/
theorem SemisimpleTensorCoordinates.finiteCoordinate_scalarEtaleModel
    {k K C J : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Countable K] [Algebra k K] [CommRing C] [Algebra k C]
    (F : SemisimpleTensorCoordinates k C) (s : Finset J) (t : Finset F.index)
    (hFactors : ∀ i, GeometricallyFactorial k (F.factor i))
    (ε : finiteValueCoordinateAlgebra F.factor s t →ₐ[k] k) :
    let A := finiteValueCoordinateAlgebra F.factor s t
    let R := K ⊗[k] A
    let Ω := AlgebraicClosure K
    let U := Ω ⊗[k] A
    (∀ u : Uˣ, ∃ a : Ω, algebraMap Ω U a = (u : U)) →
      HasScalarEtaleModels K R := by
  intro A R Ω U hUnits
  exact scalarEtaleModel_of_chart (K := K)
    (finiteValueCoordinateAlgebra_geometricallyFactorial F.factor hFactors s t) ε
    (F.finiteCoordinate_geometricBigCell (Ω := Ω) s t) hUnits

end

end EValuesFactorization
