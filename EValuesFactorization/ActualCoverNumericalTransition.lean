import EValuesFactorization.WidePVNumericalChart

/-! Transporting a common-degree marked transition to the actual value algebras. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
  actualPVBaseAlgebra actualPVBaseModule actualPVBaseAction actualPVTensorSquareRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure actualPVTensorSquareSemiring
  widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4096

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ} {Y₀ : Matrix ι ι A₀} {Y₁ : Matrix κ κ A₀}
  (U₀ : RamifiedFundamental F Y₀) (U₁ : RamifiedFundamental G Y₁)

local notation "S" => wideFrobeniusAlgebra F
local notation "T" => wideFrobeniusAlgebra G
local notation "I" => ramifiedOrdinaryFiberIdeal k₀
local notation "X₀" => widePVActualStageTorsor U₀
local notation "X₁" => widePVActualStageTorsor U₁

/-- The given comparison acts in the numerical charts of every pair of
compatible marked points on the same inclusion of value stages. -/
def IsWidePVNumericalTransition (hST : S ≤ T) (t : widePVGroup U₀ → widePVGroup U₁) : Prop :=
  ∀ (p : wideStageValues S →ₐ[k₀] k₀) (z : wideStageValues T →ₐ[k₀] k₀),
    z.comp (Subalgebra.inclusion (wideStageValues_mono hST)) = p → ∀ x : wideStageValues S,
      widePVActualNumericalChart U₁ z (Subalgebra.inclusion (wideStageValues_mono hST) x) =
        t (widePVActualNumericalChart U₀ p x)

theorem widePVNumericalTransition_eq_of_point (hST : S ≤ T)
    (z : wideStageValues T →ₐ[k₀] k₀) {t v : widePVGroup U₀ → widePVGroup U₁}
    (ht : IsWidePVNumericalTransition U₀ U₁ hST t)
    (hv : IsWidePVNumericalTransition U₀ U₁ hST v) :
    t = v := by
  let p := z.comp (Subalgebra.inclusion (wideStageValues_mono hST))
  funext x
  obtain ⟨a, rfl⟩ := (widePVActualNumericalChart U₀ p).surjective x
  exact (ht p z rfl a).symm.trans (hv p z rfl a)

local notation "C₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U₀.degree)
  (wideCommonRamificationDerivation S U₀.degree (Nat.pos_of_ne_zero U₀.positive) (wideFrobeniusAlgebra_stable F))
  (widePVActualStageDerivation_algebraMap U₀)
local notation "C₁" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U₁.degree)
  (wideCommonRamificationDerivation T U₁.degree (Nat.pos_of_ne_zero U₁.positive) (wideFrobeniusAlgebra_stable G))
  (widePVActualStageDerivation_algebraMap U₁)

local instance sourceCoverMarkedHopf : HopfAlgebra k₀ C₀ := widePVActualStageHopf U₀
local instance targetCoverMarkedHopf : HopfAlgebra k₀ C₁ := widePVActualStageHopf U₁

/-- A comparison on the marked ordinary fibers at the common degree
induces the same comparison on the original numerical value algebras. -/
theorem isWidePVNumericalTransition_of_commonDegreeMarked
    (hST : S ≤ T) {r : ℕ} (h₀r : U₀.degree ∣ r) (h₁r : U₁.degree ∣ r)
    (g : C₀ → C₁) (t : widePVGroup U₀ → widePVGroup U₁)
    (hCompare : ∀ a, widePVActualStageGroupEquiv U₁ (g a) = t (widePVActualStageGroupEquiv U₀ a))
    (hMark :
      let i₀ := (ramifiedRelativeStageRefinement k₀ h₀r (AlgHom.id R₀ S)).restrictScalars k₀
      let i₁ := (ramifiedRelativeStageRefinement k₀ h₁r (AlgHom.id R₀ T)).restrictScalars k₀
      let s := ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion hST)
      ∀ (p : P r S →ₐ[k₀] k₀) (z : P r T →ₐ[k₀] k₀)
        (hp : p.comp (IsScalarTower.toAlgHom k₀ (Q r) (P r S)) = ramifiedLogMarkedPoint k₀ r)
        (hz : z.comp (IsScalarTower.toAlgHom k₀ (Q r) (P r T)) = ramifiedLogMarkedPoint k₀ r),
        z.comp (s.restrictScalars k₀) = p →
        ∀ x : P U₀.degree S ⧸ I U₀.degree S,
          ramifiedMarkedOrdinaryFiberChart k₀ X₁ (z.comp i₁) (ramifiedMarkedPoint_pullback k₀ h₁r z hz)
              (ramifiedOrdinaryFiberMapOfCommonDegree k₀ h₀r h₁r s x) =
            g (ramifiedMarkedOrdinaryFiberChart k₀ X₀ (p.comp i₀)
              (ramifiedMarkedPoint_pullback k₀ h₀r p hp) x)) :
    IsWidePVNumericalTransition U₀ U₁ hST t := by
  intro p z hpz x
  let P₀ := widePVActualValuePoint U₀ p
  let P₁ := widePVActualValuePoint U₁ z
  let hP₀ := widePVActualValuePoint_over_base U₀ p
  let hP₁ := widePVActualValuePoint_over_base U₁ z
  let s₀ := ramifiedMarkedPoint_refine k₀ P₀ hP₀ h₀r
  let s₁ := ramifiedMarkedPoint_refine k₀ P₁ hP₁ h₁r
  let hs₀ := ramifiedMarkedPoint_refine_over_base k₀ P₀ hP₀ h₀r
  let hs₁ := ramifiedMarkedPoint_refine_over_base k₀ P₁ hP₁ h₁r
  let s := ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion hST)
  have hst : s₁.comp (s.restrictScalars k₀) = s₀ :=
    widePVActualValuePoint_refine_compatible U₀ U₁ hST h₀r h₁r p z hpz
  let c₀ := ramifiedMarkedOrdinaryFiberChart k₀ X₀ P₀ hP₀
  let a := (widePVActualFiberValueEquiv U₀).symm x
  let b := (widePVActualFiberValueEquiv U₁).symm (Subalgebra.inclusion (wideStageValues_mono hST) x)
  have hb : b = ramifiedOrdinaryFiberMapOfCommonDegree k₀ h₀r h₁r s a := by
    apply (widePVActualFiberValueEquiv U₁).injective
    change (widePVActualFiberValueEquiv U₁) ((widePVActualFiberValueEquiv U₁).symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    exact ((widePVActualFiberValueEquiv_transition U₀ U₁ hST h₀r h₁r a).trans
      (congrArg (Subalgebra.inclusion (wideStageValues_mono hST))
        ((widePVActualFiberValueEquiv U₀).apply_symm_apply x))).symm
  have hPull₀ : s₀.comp ((ramifiedRelativeStageRefinement k₀ h₀r (AlgHom.id R₀ S)).restrictScalars k₀) = P₀ :=
    AlgHom.ext (ramifiedMarkedPoint_refine_restrict k₀ P₀ hP₀ h₀r)
  have hPull₁ : s₁.comp ((ramifiedRelativeStageRefinement k₀ h₁r (AlgHom.id R₀ T)).restrictScalars k₀) = P₁ :=
    AlgHom.ext (ramifiedMarkedPoint_refine_restrict k₀ P₁ hP₁ h₁r)
  have hx := hMark s₀ s₁ hs₀ hs₁ hst a
  rw [ramifiedMarkedOrdinaryFiberChart_congr_point k₀ X₀
      (ramifiedMarkedPoint_pullback k₀ h₀r s₀ hs₀) hP₀ hPull₀,
    ramifiedMarkedOrdinaryFiberChart_congr_point k₀ X₁
      (ramifiedMarkedPoint_pullback k₀ h₁r s₁ hs₁) hP₁ hPull₁, ← hb] at hx
  rw [widePVActualNumericalChart_apply, widePVActualNumericalChart_apply]
  exact (congrArg (widePVActualStageGroupEquiv U₁) hx).trans (hCompare (c₀ a))

end EValuesFactorization
