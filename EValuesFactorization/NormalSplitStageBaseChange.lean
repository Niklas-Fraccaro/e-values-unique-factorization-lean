import EValuesFactorization.NormalExponentialLatticeBaseChange
import EValuesFactorization.NormalGeometricTensor
import EValuesFactorization.SplitTransitionBaseChange
import EValuesFactorization.SplitStageAbelianGalois

/-! Normality over a split value-stage inclusion, after an arbitrary normal base change. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

local instance normalSplitField : Field k₀ := inferInstance
local instance normalSplitGroundClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance normalSplitLatticeAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra
local instance normalSplitLatticeModule (H : AddSubgroup k₀) :
    Module k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra.toModule

local instance normalSplitSmulCommClass {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] : SMulCommClass R S A where
  smul_comm _ _ _ := by simp only [Algebra.smul_def]; ac_rfl

private def algebraViaBaseIso {X U N : Type} [CommRing X] [CommRing U] [CommRing N]
    [Algebra X N] (e : X ≃+* U) : Algebra U N :=
  ((algebraMap X N).comp e.symm.toRingHom).toAlgebra

private theorem normal_baseChange_of_ring_models
    {X Y U V N : Type} [CommRing X] [CommRing Y] [CommRing U] [CommRing V] [CommRing N]
    [Algebra X Y] [Algebra U V] [Algebra X N] [IsDomain (N ⊗[X] Y)]
    (eX : X ≃+* U) (eY : Y ≃+* V)
    (h : ∀ x : X, eY (algebraMap X Y x) = algebraMap U V (eX x))
    (hNormal : letI : Algebra U N := algebraViaBaseIso eX
      ∀ [IsDomain (N ⊗[U] V)], IsIntegrallyClosed (N ⊗[U] V)) :
    IsIntegrallyClosed (N ⊗[X] Y) := by
  letI : Algebra U N := algebraViaBaseIso eX
  let t := tensorProductEquiv_of_baseEquiv (B := N) eX eY
    (fun x => congrArg (algebraMap X N) (eX.symm_apply_apply x)) h
  letI : IsDomain (N ⊗[U] V) := Function.Injective.isDomain t.symm.toRingHom t.symm.injective
  letI : IsIntegrallyClosed (N ⊗[U] V) := hNormal
  exact isIntegrallyClosed_of_equiv (A := N ⊗[U] V) t.symm.toRingEquiv

set_option maxHeartbeats 950000 in
set_option synthInstance.maxHeartbeats 130000 in
private theorem normal_split_tensor_model
    {k A B C D N : Type} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    [Algebra A B] [IsScalarTower k A B] [Algebra (A ⊗[k] C) N]
    (hD : GeometricallyFactorial k D)
    (hLattice : ∀ [Algebra k N] [Algebra A N] [IsScalarTower k A N] [IsDomain (N ⊗[A] B)],
      IsIntegrallyClosed (N ⊗[A] B)) :
    let X := A ⊗[k] C
    let Y := B ⊗[k] (C ⊗[k] D)
    let g : X →ₐ[k] Y := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B)
      Algebra.TensorProduct.includeLeft
    letI : Algebra X Y := g.toRingHom.toAlgebra
    ∀ [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y) := by
  let X := A ⊗[k] C
  let Y := B ⊗[k] (C ⊗[k] D)
  let g : X →ₐ[k] Y := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B)
    Algebra.TensorProduct.includeLeft
  letI : Algebra X Y := g.toRingHom.toAlgebra
  change ∀ [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y)
  intro _
  letI : IsDomain D := hD.domain
  letI : Algebra A N := ((algebraMap X N).comp (algebraMap A X)).toAlgebra
  letI : IsScalarTower A X N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra k N := ((algebraMap A N).comp (algebraMap k A)).toAlgebra
  letI : IsScalarTower k A N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P := N ⊗[A] B
  letI : Algebra k P := Algebra.TensorProduct.leftAlgebra
  let Q := P ⊗[k] D
  let t : (N ⊗[X] Y) ≃+* Q := splitTransitionBaseChangeEquiv
    (k := k) (A := A) (B := B) (C := C) (D := D) (N := N)
  letI : IsDomain Q := Function.Injective.isDomain t.symm.toRingHom t.symm.injective
  have hP : Function.Injective (algebraMap P Q) :=
    Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := P) (B := D) (algebraMap k D).injective
  letI : IsDomain P := Function.Injective.isDomain (algebraMap P Q) hP
  letI : IsIntegrallyClosed P := hLattice
  letI : IsIntegrallyClosed Q := hD.isIntegrallyClosed_tensor
  exact isIntegrallyClosed_of_equiv (A := Q) t.symm

set_option maxHeartbeats 950000 in
private theorem normal_split_of_ring_models
    {k A B C D X Y N : Type} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [CommRing X] [CommRing Y] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    [Algebra A B] [IsScalarTower k A B] [Algebra X Y] [Algebra X N] [IsDomain (N ⊗[X] Y)]
    (hD : GeometricallyFactorial k D) (a : X ≃+* (A ⊗[k] C)) (b : Y ≃+* (B ⊗[k] (C ⊗[k] D)))
    (hc : ∀ x : X, b (algebraMap X Y x) = (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k A B) Algebra.TensorProduct.includeLeft) (a x))
    (hLattice : ∀ [Algebra k N] [Algebra A N] [IsScalarTower k A N] [IsDomain (N ⊗[A] B)],
      IsIntegrallyClosed (N ⊗[A] B)) : IsIntegrallyClosed (N ⊗[X] Y) := by
  let g : (A ⊗[k] C) →ₐ[k] (B ⊗[k] (C ⊗[k] D)) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) Algebra.TensorProduct.includeLeft
  letI : Algebra (A ⊗[k] C) (B ⊗[k] (C ⊗[k] D)) := g.toRingHom.toAlgebra
  refine normal_baseChange_of_ring_models a b hc ?_
  letI : Algebra (A ⊗[k] C) N := algebraViaBaseIso a
  change ∀ [IsDomain (N ⊗[A ⊗[k] C] (B ⊗[k] (C ⊗[k] D)))],
    IsIntegrallyClosed (N ⊗[A ⊗[k] C] (B ⊗[k] (C ⊗[k] D)))
  intro _
  exact normal_split_tensor_model hD hLattice

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A split chart with geometrically factorial added coordinates preserves normality under
a normal base change whenever the resulting tensor algebra is a domain. -/
theorem SplitValueStageChart.isIntegrallyClosed_baseChange
    {R N : Type} [CommRing R] {X Y : Subring R} {h : X ≤ Y} (c : SplitValueStageChart X Y h)
    (hD : GeometricallyFactorial k₀ c.D) [CommRing N] [IsDomain N] [IsIntegrallyClosed N] [Algebra X N] :
    letI : Algebra X Y := (Subring.inclusion h).toAlgebra
    ∀ [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y) := by
  letI : Algebra X Y := (Subring.inclusion h).toAlgebra
  change ∀ [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y)
  intro _
  let A := exponentialSubgroupAlgebra c.H
  let B := exponentialSubgroupAlgebra c.J
  letI : Algebra A B := exponentialSubgroupExtension c.lattice_le
  letI : IsScalarTower k₀ A B := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  refine normal_split_of_ring_models (k := k₀) (A := A) (B := B) (N := N) hD
    c.lower c.upper c.compatible ?_
  exact isIntegrallyClosed_exponentialLattice_baseChange (B := N) c.lattice_le c.upper_fg

end

end EValuesFactorization
