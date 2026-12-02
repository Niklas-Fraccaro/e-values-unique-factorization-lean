import EValuesFactorization.WidePVRelativeNumericalTransition

/-! The actual numerical charts intertwine inclusion with relative group quotients. -/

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
attribute [local instance 3500] actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring widePVGroupCoordinateRing
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 4300000
set_option maxRecDepth 4096

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ}
  {Y : Matrix ι ι A₀} {Z : Matrix κ κ A₀}
  (P : RamifiedFundamental F Y) (U : RamifiedFundamental G Z)

local notation "S₀" => wideFrobeniusAlgebra F
local notation "T₀" => wideFrobeniusAlgebra G
local notation "V" => wideStageValues
local notation "S" => RamifiedRelativeStage k₀

local notation "dₚ" => wideCommonRamificationDerivation S₀ P.degree
  (Nat.pos_of_ne_zero P.positive) (wideFrobeniusAlgebra_stable F)
local notation "dᵤ" => wideCommonRamificationDerivation T₀ U.degree
  (Nat.pos_of_ne_zero U.positive) (wideFrobeniusAlgebra_stable G)
local notation "Cₚ" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ P.degree) dₚ
  (widePVActualStageDerivation_algebraMap P)
local notation "Cᵤ" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U.degree) dᵤ
  (widePVActualStageDerivation_algebraMap U)
local instance sourceTransportActualHopf : HopfAlgebra k₀ Cₚ := widePVActualStageHopf P
local instance targetTransportActualHopf : HopfAlgebra k₀ Cᵤ := widePVActualStageHopf U

local notation "aₚ" => widePVActualFiberValueEquiv P
local notation "aᵤ" => widePVActualFiberValueEquiv U
local notation "pₚ" => widePVActualValuePoint P
local notation "pᵤ" => widePVActualValuePoint U
local notation "cₚ" => ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P)
local notation "cᵤ" => ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor U)


set_option maxHeartbeats 2200000 in
/-- For each inclusion one injective group-coordinate map works in the charts
of all pairs of compatible points. -/
theorem exists_widePVNumericalTransition (h : S₀ ≤ T₀) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : widePVGroup P →ₐc[k₀] widePVGroup U, Function.Injective j ∧
      ∀ (p : V S₀ →ₐ[k₀] k₀) (t : V T₀ →ₐ[k₀] k₀),
        t.comp (Subalgebra.inclusion (wideStageValues_mono h)) = p → ∀ v : V S₀,
          widePVActualNumericalChart U t (Subalgebra.inclusion (wideStageValues_mono h) v) =
            j (widePVActualNumericalChart P p v) := by
  have hr := exists_widePVRelativeNumericalTransition (ι := ι) (κ := κ)
    (F := F) (G := G) (Y := Y) (Z := Z) P U h
  obtain ⟨j, hj, hjChart⟩ := hr
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
  let eP := widePVActualStageGroupEquiv P
  let eU := widePVActualStageGroupEquiv U
  let j' : widePVGroup P →ₐc[k₀] widePVGroup U := eU.toBialgHom.comp (j.comp eP.symm.toBialgHom)
  refine ⟨j', eU.injective.comp (hj.comp eP.symm.injective), ?_⟩
  intro p t hpt v
  let x := cₚ (pₚ p) (widePVActualValuePoint_over_base P p) ((aₚ).symm v)
  let y := cᵤ (pᵤ t) (widePVActualValuePoint_over_base U t)
    ((aᵤ).symm (Subalgebra.inclusion (wideStageValues_mono h) v))
  calc
    _ = eU y := widePVActualNumericalChart_apply U t _
    _ = eU (j x) := congrArg eU (hjChart p t hpt v)
    _ = j' (eP x) := congrArg (fun z => eU (j z)) (eP.symm_apply_apply x).symm
    _ = _ := congrArg j' (widePVActualNumericalChart_apply P p v).symm

end

end EValuesFactorization
