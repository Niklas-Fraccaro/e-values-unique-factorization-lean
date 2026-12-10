import EValuesFactorization.LatticeProductCoordinates
import EValuesFactorization.NormalLatticeProductBaseChange
import EValuesFactorization.TensorBaseRingEquiv

/-! Normality over the actual inclusions of finitely generated exponential lattices. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

local instance normalLatticeField : Field k₀ := inferInstance
local instance normalLatticeAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

private theorem normal_baseChange_of_lattice_coordinates
    {k G R U B : Type} [Field k] [CharZero k] [AddCommGroup G] [NoZeroSMulDivisors ℤ G]
    [CommRing R] [CommRing U] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra k R] [Algebra k U] [Algebra k B] [Algebra R U] [Algebra R B]
    [IsScalarTower k R U] [IsScalarTower k R B] [IsDomain (B ⊗[R] U)]
    {H J : AddSubgroup G} (h : H ≤ J) (hJ : J.FG)
    (a : AddMonoidAlgebra k H ≃ₐ[k] R) (b : AddMonoidAlgebra k J ≃ₐ[k] U)
    (hi : ∀ x : H, algebraMap R U (a (AddMonoidAlgebra.single x 1)) =
      b (AddMonoidAlgebra.single (AddSubgroup.inclusion h x) 1)) :
    IsIntegrallyClosed (B ⊗[R] U) := by
  obtain ⟨n, m, e, D, u, v, hD, hcoord⟩ := exists_exponentStage_product_coordinates h hJ
  letI := hD
  let ι := {i : Fin m // i ∉ Set.range e}
  let L := Fin n → ℤ
  let R' := AddMonoidAlgebra k D
  let U' := AddMonoidAlgebra k (L × (ι →₀ ℤ))
  let map := (AddMonoidHom.inl L (ι →₀ ℤ)).comp D.subtype
  let j : R' →ₐ[k] U' := AddMonoidAlgebra.mapDomainAlgHom k k map
  letI : Algebra R' U' := j.toRingHom.toAlgebra
  let eu := AddMonoidAlgebra.domCongr k k u
  let ev := AddMonoidAlgebra.domCongr k k v
  let eR : R ≃ₐ[k] R' := a.symm.trans eu
  let eU : U ≃ₐ[k] U' := b.symm.trans ev
  let i : R →ₐ[k] U := IsScalarTower.toAlgHom k R U
  have hcomp : (eU.toAlgHom.comp i).comp a.toAlgHom = (j.comp eR.toAlgHom).comp a.toAlgHom := by
    apply AddMonoidAlgebra.algHom_ext
    intro x
    change eU (i (a (AddMonoidAlgebra.single x 1))) = j (eR (a (AddMonoidAlgebra.single x 1)))
    rw [show i (a (AddMonoidAlgebra.single x 1)) = _ from hi x]
    change ev (b.symm (b (AddMonoidAlgebra.single (AddSubgroup.inclusion h x) 1))) =
      j (eu (a.symm (a (AddMonoidAlgebra.single x 1))))
    rw [b.symm_apply_apply, a.symm_apply_apply,
      show ev (AddMonoidAlgebra.single (AddSubgroup.inclusion h x) 1) =
        AddMonoidAlgebra.single (v (AddSubgroup.inclusion h x)) 1 from
          AddMonoidAlgebra.domCongr_single k k v _ _,
      show eu (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (u x) 1 from
          AddMonoidAlgebra.domCongr_single k k u _ _]
    change Finsupp.single (v (AddSubgroup.inclusion h x)) 1 =
      Finsupp.mapDomain map (Finsupp.single (u x) 1)
    rw [Finsupp.mapDomain_single, hcoord x]
    rfl
  have hMap (x : R) : eU (algebraMap R U x) = algebraMap R' U' (eR x) := by
    obtain ⟨y, rfl⟩ := a.surjective x
    exact AlgHom.congr_fun hcomp y
  letI : Algebra R' B := ((algebraMap R B).comp eR.symm.toRingHom).toAlgebra
  letI : IsScalarTower k R' B := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k R B c).trans (congrArg (algebraMap R B) (eR.symm.commutes c)).symm
  let t := tensorProductEquiv_of_baseEquiv (B := B) eR.toRingEquiv eU.toRingEquiv
    (fun x => congrArg (algebraMap R B) (eR.symm_apply_apply x)) hMap
  letI : IsDomain (B ⊗[R'] U') := Function.Injective.isDomain t.symm.toRingHom t.symm.injective
  letI : IsIntegrallyClosed (B ⊗[R'] U') :=
    isIntegrallyClosed_latticeProduct_baseChange (k := k) (B := B) (ι := ι) D
  exact isIntegrallyClosed_of_equiv t.symm.toRingEquiv

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The specified exponential-lattice transition preserves normality under a base change
to a normal algebra, provided the resulting tensor algebra is a domain. -/
theorem isIntegrallyClosed_exponentialLattice_baseChange
    {H J : AddSubgroup k₀} (h : H ≤ J) (hJ : J.FG)
    {B : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra k₀ B]
    [Algebra (exponentialSubgroupAlgebra H) B] [IsScalarTower k₀ (exponentialSubgroupAlgebra H) B] :
    letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) := exponentialSubgroupExtension h
    ∀ [IsDomain (B ⊗[exponentialSubgroupAlgebra H] exponentialSubgroupAlgebra J)],
      IsIntegrallyClosed (B ⊗[exponentialSubgroupAlgebra H] exponentialSubgroupAlgebra J) := by
  let R := exponentialSubgroupAlgebra H
  let U := exponentialSubgroupAlgebra J
  letI : Algebra R U := exponentialSubgroupExtension h
  intro _
  letI : IsScalarTower k₀ R U := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  letI : NoZeroSMulDivisors ℤ k₀ := NoZeroSMulDivisors.int_of_charZero k₀ k₀
  let a := exponentialSubgroupEquiv H exponentialIndependence
  let b := exponentialSubgroupEquiv J exponentialIndependence
  refine normal_baseChange_of_lattice_coordinates (B := B) h hJ a b fun x => ?_
  apply Subtype.ext
  change exponentialEval (Finsupp.mapDomain H.subtype (Finsupp.single x 1)) =
    exponentialEval (Finsupp.mapDomain J.subtype (Finsupp.single (AddSubgroup.inclusion h x) 1))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

end

end EValuesFactorization
