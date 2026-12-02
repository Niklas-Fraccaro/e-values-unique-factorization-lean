import EValuesFactorization.WidePVActualStage
import EValuesFactorization.PVCommonDegreeTransition
import EValuesFactorization.HopfPointTower

/-! Inclusions of actual Frobenius prefactors yield homomorphisms of the
relative PV groups using their common ramified Taylor realization. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL
local notation "R₀" => LaurentPolynomial k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction
  wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring widePVGroupCoordinateRing
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ}
  {Y : Matrix ι ι A₀} {Z : Matrix κ κ A₀}
  (P : RamifiedFundamental F Y) (U : RamifiedFundamental G Z)

/-- Nested actual Laurent stages have an injective comparison on relative
Hopf coordinates after choosing a common ramification. -/
theorem exists_widePVGroupTransition (h : wideFrobeniusAlgebra F ≤ wideFrobeniusAlgebra G) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : widePVGroup P →ₐc[k₀] widePVGroup U, Function.Injective j := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
  letI := widePVActualStageHopf P
  letI := widePVActualStageHopf U
  let S := wideFrobeniusAlgebra F
  let T := wideFrobeniusAlgebra G
  let r := P.degree * U.degree
  have hp : 0 < P.degree := Nat.pos_of_ne_zero P.positive
  have hq : 0 < U.degree := Nat.pos_of_ne_zero U.positive
  have hr : 0 < r := Nat.mul_pos hp hq
  have hpr : P.degree ∣ r := dvd_mul_right P.degree U.degree
  have hqr : U.degree ∣ r := dvd_mul_left U.degree P.degree
  have hS := wideFrobeniusAlgebra_stable F
  have hT := wideFrobeniusAlgebra_stable G
  letI : Nontrivial (RamifiedRelativeStage k₀ r S) := (wideCommonRamification_isDomain S r hr).toNontrivial
  letI : Nontrivial (RamifiedRelativeStage k₀ r T) := (wideCommonRamification_isDomain T r hr).toNontrivial
  let f := ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion h)
  obtain ⟨j, hj⟩ := exists_ramifiedCommonDegreeTransition k₀ hpr hqr hp hq hr
    (wideStageEulerDerivation S hS) (wideStageEulerDerivation T hT)
    (wideStageEulerDerivation_algebraMap S hS) (wideStageEulerDerivation_algebraMap T hT)
    (widePVActualStageTorsor P) (widePVActualStageTorsor U)
    (widePVActualStageTorsor_differential P) (widePVActualStageTorsor_differential U)
    (wideCommonRamification_constants S r hr hS) (wideCommonRamification_constants T r hr hT) f
    (wideCommonRamificationInclusion_differential h r hr hS hT)
    (wideCommonRamificationInclusion_injective h r hr)
  let eP := widePVActualStageGroupEquiv P
  let eU := widePVActualStageGroupEquiv U
  let j' : widePVGroup P →ₐc[k₀] widePVGroup U := eU.toBialgHom.comp (j.comp eP.symm.toBialgHom)
  have hj' : Function.Injective j' := eU.injective.comp (hj.comp eP.symm.injective)
  exact ⟨j', hj'⟩

set_option maxHeartbeats 5000000 in
/-- The comparison between the actual relative groups is surjective on algebraic points. -/
theorem exists_widePVGroupTransition_surjectiveOnPoints
    (h : wideFrobeniusAlgebra F ≤ wideFrobeniusAlgebra G) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : widePVGroup P →ₐc[k₀] widePVGroup U, Function.Injective j ∧
      Function.Surjective (fun p : widePVGroup U →ₐ[k₀] k₀ => p.comp (j : widePVGroup P →ₐ[k₀] widePVGroup U)) := by
  have hTransition := exists_widePVGroupTransition (F := F) (G := G) (Y := Y) (Z := Z) P U h
  rcases hTransition with ⟨j, hj⟩
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
  letI : Algebra.FiniteType k₀ (widePVGroup P) := widePVGroup_finiteType P
  letI : Algebra.FiniteType k₀ (widePVGroup U) := widePVGroup_finiteType U
  letI : IsDomain (widePVGroup U) := widePVGroup_isDomain U
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  exact ⟨j, hj, hopfPointRestriction_surjective_of_injective
    (k := k₀) (Q := widePVGroup P) (H := widePVGroup U) j hj⟩

end

end EValuesFactorization
