import EValuesFactorization.ScalarCoordinateStageTower
import EValuesFactorization.NormalGeometricTensor
import EValuesFactorization.NormalPolynomialCharts
import EValuesFactorization.TensorBaseRingEquiv

/-! Normality under base change of scalar coordinate stages. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open Function

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

variable {k K C J I : Type} [Field k] [Field K] [Algebra k K] [CommRing C] [Algebra k C]

set_option synthInstance.maxHeartbeats 150000

set_option maxHeartbeats 1400000 in
private theorem scalarSplitTensor_isIntegrallyClosed
    {L Q N : Type} [IsAlgClosed k]
    [CommRing L] [CommRing Q] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    [Algebra k L] [Algebra k Q] [Algebra L N] [Algebra k N] [IsScalarTower k L N]
    [IsDomain (N ⊗[L] (L ⊗[k] Q))]
    (hQ : GeometricallyFactorial k Q) : IsIntegrallyClosed (N ⊗[L] (L ⊗[k] Q)) := by
  let e := Algebra.TensorProduct.cancelBaseChange k L N N Q
  letI : IsDomain (N ⊗[k] Q) := Function.Injective.isDomain e.symm.toRingEquiv.toRingHom e.symm.injective
  letI : IsDomain Q := hQ.domain
  letI : IsIntegrallyClosed (N ⊗[k] Q) := hQ.isIntegrallyClosed_tensor
  exact isIntegrallyClosed_of_equiv (A := N ⊗[k] Q) e.symm.toRingEquiv

set_option maxHeartbeats 1200000 in
private theorem scalarRange_isIntegrallyClosed_of_split
    {L M Q R : Type} [IsAlgClosed k]
    [CommRing L] [CommRing M] [CommRing Q] [CommRing R]
    [Algebra k L] [Algebra k M] [Algebra k Q]
    [Algebra K L] [Algebra K M] [Algebra K R] [IsScalarTower k K L] [IsScalarTower k K M]
    (j : L →ₐ[K] R) (j' : M →ₐ[K] R) (hj : Injective j) (hj' : Injective j')
    (c : L →ₐ[K] M) (hc : j'.comp c = j) (hle : j.range ≤ j'.range)
    (v : M ≃ₐ[k] L ⊗[k] Q)
    (hv : v.toAlgHom.comp (c.restrictScalars k) = Algebra.TensorProduct.includeLeft)
    (hQ : GeometricallyFactorial k Q)
    (N : Type) [CommRing N] [IsDomain N] [IsIntegrallyClosed N] :
    let X := j.range.toSubring
    let Y := j'.range.toSubring
    letI : Algebra X Y := (Subring.inclusion hle).toAlgebra
    ∀ [Algebra X N] [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y) := by
  let X := j.range.toSubring
  let Y := j'.range.toSubring
  let B := L ⊗[k] Q
  let f : X →+* Y := Subring.inclusion hle
  letI : Algebra X Y := f.toAlgebra
  change ∀ [Algebra X N] [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y)
  intro _ _
  let eL := AlgEquiv.ofInjective j hj
  let eY := AlgEquiv.ofInjective j' hj'
  let eB : Y ≃+* B := eY.symm.toRingEquiv.trans v.toRingEquiv
  letI : Algebra L N := ((algebraMap X N).comp eL.toRingEquiv.toRingHom).toAlgebra
  letI : Algebra k N := ((algebraMap L N).comp (algebraMap k L)).toAlgebra
  letI : IsScalarTower k L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h (x : X) : eB (algebraMap X Y x) = algebraMap L B (eL.symm x) := by
    obtain ⟨l, rfl⟩ := eL.surjective x
    have hIncl : f (eL l) = eY (c l) := Subtype.ext (AlgHom.congr_fun hc l).symm
    change v (eY.symm (f (eL l))) = algebraMap L B (eL.symm (eL l))
    rw [hIncl, eY.symm_apply_apply, eL.symm_apply_apply]
    exact AlgHom.congr_fun hv l
  let u : (N ⊗[X] Y) ≃+* (N ⊗[L] B) :=
    (tensorProductEquiv_of_baseEquiv (R := X) (S := L) (B := N) (C := Y) (D := B)
      eL.symm.toRingEquiv eB (fun x => congrArg (algebraMap X N) (eL.apply_symm_apply x)) h).toRingEquiv
  letI : IsDomain (N ⊗[L] B) := Function.Injective.isDomain u.symm.toRingHom u.symm.injective
  letI : IsIntegrallyClosed (N ⊗[L] B) := scalarSplitTensor_isIntegrallyClosed (L := L) hQ
  exact isIntegrallyClosed_of_equiv (A := N ⊗[L] B) u.symm

set_option maxHeartbeats 1800000 in
/-- The literal inclusions of scalar coordinate stages preserve normality
after a normal domain base change whose tensor algebra is a domain. -/
theorem scalarCoordinateStage_transition_isIntegrallyClosed
    [IsAlgClosed k] (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (hFactors : ∀ i, GeometricallyFactorial k (F i))
    {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t')
    (N : Type) [CommRing N] [IsDomain N] [IsIntegrallyClosed N] :
    let X := (scalarCoordinateStageMap (K := K) F s t).range.toSubring
    let Y := (scalarCoordinateStageMap (K := K) F s' t').range.toSubring
    let hle : X ≤ Y := scalarCoordinateStage_range_mono F hs ht
    letI : Algebra X Y := (Subring.inclusion hle).toAlgebra
    ∀ [Algebra X N] [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y) := by
  let A := finiteValueCoordinateAlgebra F s t
  let A' := finiteValueCoordinateAlgebra F s' t'
  classical
  let Q := finiteValueCoordinateAlgebra F (s' \ s) (t' \ t)
  let j := scalarCoordinateStageMap (K := K) F s t
  let j' := scalarCoordinateStageMap (K := K) F s' t'
  obtain ⟨e, he⟩ := exists_finiteValueCoordinateSplit F hs ht
  let p : A →ₐ[k] A' := Algebra.TensorProduct.map
    (MvPolynomial.rename (R := k) (fun j : s => (⟨j.val, hs j.property⟩ : s'))) (finiteSupportInclusion F ht)
  obtain ⟨v, hv⟩ := scalarSplitTensor (K := K) p e he
  have hQ : GeometricallyFactorial k Q :=
    finiteValueCoordinateAlgebra_geometricallyFactorial (k := k) F hFactors (s' \ s) (t' \ t)
  let X := j.range.toSubring
  let Y := j'.range.toSubring
  let hle : X ≤ Y := scalarCoordinateStage_range_mono F hs ht
  letI : Algebra X Y := (Subring.inclusion hle).toAlgebra
  change ∀ [Algebra X N] [IsDomain (N ⊗[X] Y)], IsIntegrallyClosed (N ⊗[X] Y)
  intro _ _
  exact scalarRange_isIntegrallyClosed_of_split j j'
    (scalarCoordinateStageMap_injective F hF s t) (scalarCoordinateStageMap_injective F hF s' t')
    (scalarCoordinateTransition (K := K) F hs ht) (scalarCoordinateStageMap_comp F hs ht)
    hle v hv hQ N

end

end EValuesFactorization
