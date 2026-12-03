import EValuesFactorization.AbsoluteRamifiedStagePointData
import EValuesFactorization.TorsorGroupTransport
import EValuesFactorization.WidePVActualStage

/-! The original marked value stage has the absolute differential group
over its Laurent line, with its precise relative subgroup and deck steps. -/

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct Polynomial

namespace EValuesFactorization

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra (IntermediateField.toSubfield (algebraicClosure ℚ ℂ)))}
  (W : RamifiedFundamental F Y)

local notation "S₀" => (wideFrobeniusAlgebra F : Type)
local notation "Q₀" => RamifiedLogBase k₀ W.degree
local notation "P₀" => RamifiedRelativeStage k₀ W.degree S₀
local notation "δ₀" => ramifiedLogEulerDerivation k₀ W.degree
local notation "D₀" => wideCommonRamificationDerivation (wideFrobeniusAlgebra F) W.degree
  (Nat.pos_of_ne_zero W.positive) (wideFrobeniusAlgebra_stable F)
local notation "H₀" => pvConstantAlgebra δ₀ D₀ (widePVActualStageDerivation_algebraMap W)

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance 3500] actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction
  actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 4000] Algebra.toModule Algebra.toSMul
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra
  originalPVConstantsRing originalPVConstantsAlgebra
attribute [local instance] actualPVStageNontrivial

private def coactionOnGround {k B P H : Type} [Field k]
    [CommRing B] [CommRing P] [CommRing H] [Algebra k B] [Algebra k P]
    [Algebra B P] [IsScalarTower k B P] [HopfAlgebra k H]
    (X : AffineHopfTorsor k B P H) : P →ₐ[k] P ⊗[k] H := by
  let c := X.coaction
  refine ⟨c.toRingHom, fun x => ?_⟩
  have h := IsScalarTower.algebraMap_apply k B P x
  change c (algebraMap k P x) = (algebraMap k P x) ⊗ₜ[k] (1 : H)
  rw [h]
  exact c.commutes (algebraMap k B x)

local instance widePVAbsoluteNativeHopf : HopfAlgebra k₀ H₀ := widePVActualStageHopf W
local instance widePVAbsolutePublicHopf : HopfAlgebra k₀ (widePVGroup W) := widePVGroupHopf W

set_option maxHeartbeats 1800000 in
/-- The native relative coaction expressed in the original numerical
group coordinates. -/
def widePVPublicStageCoaction : P₀ →ₐ[k₀] P₀ ⊗[k₀] widePVGroup W := by
  let f := (widePVActualStageGroupEquiv W).toAlgEquiv.toAlgHom
  exact (Algebra.TensorProduct.map (AlgHom.id k₀ P₀) f).comp (coactionOnGround (widePVActualStageTorsor W))

theorem widePVPublicStageCoaction_apply (a : P₀) :
    widePVPublicStageCoaction W a =
      Algebra.TensorProduct.map (AlgHom.id k₀ P₀)
        (widePVActualStageGroupEquiv W).toAlgEquiv.toAlgHom ((widePVActualStageTorsor W).coaction a) := rfl

set_option maxHeartbeats 1400000 in
private theorem widePVActualStage_base_injective :
    Function.Injective (Algebra.TensorProduct.includeRight : Q₀ →ₐ[R₀] P₀) := by
  let hq := Nat.pos_of_ne_zero W.positive
  intro a b h
  have h' := congrArg (wideCommonRamificationRealization (wideFrobeniusAlgebra F) W.degree hq) h
  change (wideCommonRamificationRealization (wideFrobeniusAlgebra F) W.degree hq) ((1 : S₀) ⊗ₜ[R₀] a) =
    (wideCommonRamificationRealization (wideFrobeniusAlgebra F) W.degree hq) ((1 : S₀) ⊗ₜ[R₀] b) at h'
  rw [wideCommonRamificationRealization_right, wideCommonRamificationRealization_right] at h'
  exact Polynomial.map_injective _ (KummerExtension.toLaurent k₀ W.degree).injective
    (formalBaseEmbedding_injective h')

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxRecDepth 4096 in
/-- The absolute group of the actual original ramified PV stage has marked
polynomial branches and the literal relative-by-deck semidirect law. -/
theorem exists_widePVAbsoluteStage :
    letI : HopfAlgebra k₀ (widePVGroup W) := widePVGroupHopf W
    HasAbsoluteRamifiedStagePointData (H := widePVGroup W) W.degree D₀ (widePVPublicStageCoaction W)
      (ramifiedRelativeCoordinate k₀ W.degree S₀)
      (ramifiedRelativeLog k₀ W.degree S₀) := by
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  let hq := Nat.pos_of_ne_zero W.positive
  letI : NeZero W.degree := ⟨W.positive⟩
  letI : NeZero (W.degree : k₀) := ⟨Nat.cast_ne_zero.mpr W.positive⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k₀ W.degree
  letI : HopfAlgebra k₀ H₀ := widePVActualStageHopf W
  letI : HopfAlgebra k₀ (widePVGroup W) := widePVGroupHopf W
  letI : IsDomain (widePVGroup W) := widePVGroup_isDomain W
  letI : IsDomain P₀ := wideCommonRamification_isDomain (wideFrobeniusAlgebra F) W.degree hq
  letI : Module.Free R₀ Q₀ := ramifiedLogBase_free k₀ W.degree hq
  letI : Nontrivial (KummerExtension k₀ W.degree) :=
    (KummerExtension.toLaurent k₀ W.degree).symm.injective.nontrivial
  letI : Module.FaithfullyFlat Q₀ P₀ := widePVActualStage_faithfullyFlat W
  letI : Module.FaithfullyFlat R₀ P₀ := Module.FaithfullyFlat.trans R₀ Q₀ P₀
  obtain ⟨X, hX, hDX⟩ := exists_affineHopfTorsor_transportGroup (widePVActualStageTorsor W)
    (widePVActualStageGroupEquiv W) D₀ (widePVActualStageTorsor_differential W)
  let hS := wideFrobeniusAlgebra_stable F
  let hC := wideCommonRamification_constants (wideFrobeniusAlgebra F) W.degree hq hS
  have hRel : coactionOnGround X = widePVPublicStageCoaction W :=
    AlgHom.ext fun a => (hX a).trans (widePVPublicStageCoaction_apply W a).symm
  have hData := exists_absoluteRamifiedStagePointData hq ζ hζ
    (wideStageEulerDerivation (wideFrobeniusAlgebra F) hS)
    (wideStageEulerDerivation_algebraMap (wideFrobeniusAlgebra F) hS)
    X (widePVActualStage_base_injective W) hDX hC
  change HasAbsoluteRamifiedStagePointData (H := widePVGroup W) W.degree D₀ (coactionOnGround X)
    (ramifiedRelativeCoordinate k₀ W.degree S₀) (ramifiedRelativeLog k₀ W.degree S₀) at hData
  exact hRel ▸ hData

end EValuesFactorization
