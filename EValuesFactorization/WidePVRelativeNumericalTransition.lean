import EValuesFactorization.WidePVNumericalChart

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
local instance sourceActualHopf : HopfAlgebra k₀ Cₚ := widePVActualStageHopf P
local instance targetActualHopf : HopfAlgebra k₀ Cᵤ := widePVActualStageHopf U

local notation "fᵣ" => fun (h : S₀ ≤ T₀) (r : ℕ) =>
  ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion h)

set_option maxHeartbeats 2400000 in
private theorem exists_widePVRelativeMarkedTransition (h : S₀ ≤ T₀) {r : ℕ}
    (hpr : P.degree ∣ r) (hqr : U.degree ∣ r) (hr : 0 < r) :
    ∃ j : Cₚ →ₐc[k₀] Cᵤ, Function.Injective j ∧
      ∀ (s : S r S₀ →ₐ[k₀] k₀) (t : S r T₀ →ₐ[k₀] k₀)
        (hs : s.comp (IsScalarTower.toAlgHom k₀ (RamifiedLogBase k₀ r) (S r S₀)) =
          ramifiedLogMarkedPoint k₀ r)
        (ht : t.comp (IsScalarTower.toAlgHom k₀ (RamifiedLogBase k₀ r) (S r T₀)) =
          ramifiedLogMarkedPoint k₀ r),
        t.comp ((fᵣ h r).restrictScalars k₀) = s →
        ∀ x : S P.degree S₀ ⧸ ramifiedOrdinaryFiberIdeal k₀ P.degree S₀,
          ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor U)
            (t.comp ((ramifiedRelativeStageRefinement k₀ hqr (AlgHom.id R₀ T₀)).restrictScalars k₀))
            (ramifiedMarkedPoint_pullback k₀ hqr t ht)
            (ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr (fᵣ h r) x) =
          j (ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P)
            (s.comp ((ramifiedRelativeStageRefinement k₀ hpr (AlgHom.id R₀ S₀)).restrictScalars k₀))
            (ramifiedMarkedPoint_pullback k₀ hpr s hs) x) := by
  letI : Nontrivial (S r S₀) := (wideCommonRamification_isDomain S₀ r hr).toNontrivial
  letI : Nontrivial (S r T₀) := (wideCommonRamification_isDomain T₀ r hr).toNontrivial
  let hS := wideFrobeniusAlgebra_stable F
  let hT := wideFrobeniusAlgebra_stable G
  let hp := Nat.pos_of_ne_zero P.positive
  let hq := Nat.pos_of_ne_zero U.positive
  have hdrₛ (x : S r S₀) :
      wideCommonRamificationDerivation S₀ r hr hS x = 0 →
        ∃ c : k₀, algebraMap k₀ (S r S₀) c = x :=
    wideCommonRamification_constants S₀ r hr hS x
  have hdrₜ (x : S r T₀) :
      wideCommonRamificationDerivation T₀ r hr hT x = 0 →
        ∃ c : k₀, algebraMap k₀ (S r T₀) c = x :=
    wideCommonRamification_constants T₀ r hr hT x
  exact exists_ramifiedCommonDegreeMarkedChartTransition k₀
    («S» := S₀) (T := T₀) (H := Cₚ) (J := Cᵤ) hpr hqr hp hq hr
    (wideStageEulerDerivation S₀ hS) (wideStageEulerDerivation T₀ hT)
    (wideStageEulerDerivation_algebraMap S₀ hS) (wideStageEulerDerivation_algebraMap T₀ hT)
    (widePVActualStageTorsor P) (widePVActualStageTorsor U)
    (widePVActualStageTorsor_differential P) (widePVActualStageTorsor_differential U)
    hdrₛ hdrₜ (fᵣ h r) (wideCommonRamificationInclusion_differential h r hr hS hT)
    (wideCommonRamificationInclusion_injective h r hr)

local notation "aₚ" => widePVActualFiberValueEquiv P
local notation "aᵤ" => widePVActualFiberValueEquiv U
local notation "pₚ" => widePVActualValuePoint P
local notation "pᵤ" => widePVActualValuePoint U
local notation "cₚ" => ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor P)
local notation "cᵤ" => ramifiedMarkedOrdinaryFiberChart k₀ (widePVActualStageTorsor U)

set_option maxHeartbeats 3400000 in
theorem exists_widePVRelativeNumericalTransition (h : S₀ ≤ T₀) :
    ∃ j : Cₚ →ₐc[k₀] Cᵤ, Function.Injective j ∧
      ∀ (p : V S₀ →ₐ[k₀] k₀) (t : V T₀ →ₐ[k₀] k₀),
        t.comp (Subalgebra.inclusion (wideStageValues_mono h)) = p → ∀ v : V S₀,
          cᵤ (pᵤ t) (widePVActualValuePoint_over_base U t)
              ((aᵤ).symm (Subalgebra.inclusion (wideStageValues_mono h) v)) =
            j (cₚ (pₚ p) (widePVActualValuePoint_over_base P p) ((aₚ).symm v)) := by
  let r := P.degree * U.degree
  have hp : 0 < P.degree := Nat.pos_of_ne_zero P.positive
  have hq : 0 < U.degree := Nat.pos_of_ne_zero U.positive
  have hr : 0 < r := Nat.mul_pos hp hq
  have hpr : P.degree ∣ r := dvd_mul_right P.degree U.degree
  have hqr : U.degree ∣ r := dvd_mul_left U.degree P.degree
  let f := fᵣ h r
  obtain ⟨j, hj, hChart⟩ := exists_widePVRelativeMarkedTransition P U h hpr hqr hr
  refine ⟨j, hj, ?_⟩
  intro p t hpt v
  let p₀ := widePVActualValuePoint P p
  let t₀ := widePVActualValuePoint U t
  have hp₀ := widePVActualValuePoint_over_base P p
  have ht₀ := widePVActualValuePoint_over_base U t
  let pᵣ := ramifiedMarkedPoint_refine k₀ p₀ hp₀ hpr
  let tᵣ := ramifiedMarkedPoint_refine k₀ t₀ ht₀ hqr
  have hpᵣ := ramifiedMarkedPoint_refine_over_base k₀ p₀ hp₀ hpr
  have htᵣ := ramifiedMarkedPoint_refine_over_base k₀ t₀ ht₀ hqr
  have hptᵣ : tᵣ.comp (f.restrictScalars k₀) = pᵣ :=
    widePVActualValuePoint_refine_compatible P U h hpr hqr p t hpt
  have hpull : pᵣ.comp ((ramifiedRelativeStageRefinement k₀ hpr
      (AlgHom.id R₀ S₀)).restrictScalars k₀) = p₀ :=
    AlgHom.ext (ramifiedMarkedPoint_refine_restrict k₀ p₀ hp₀ hpr)
  have htull : tᵣ.comp ((ramifiedRelativeStageRefinement k₀ hqr
      (AlgHom.id R₀ T₀)).restrictScalars k₀) = t₀ :=
    AlgHom.ext (ramifiedMarkedPoint_refine_restrict k₀ t₀ ht₀ hqr)
  let x := (aₚ).symm v
  let y := ramifiedOrdinaryFiberMapOfCommonDegree k₀ hpr hqr f x
  have hy : (aᵤ).symm (Subalgebra.inclusion (wideStageValues_mono h) v) = y := by
    apply (aᵤ).injective
    rw [(aᵤ).apply_symm_apply]
    exact ((widePVActualFiberValueEquiv_transition P U h hpr hqr x).trans
      (congrArg (Subalgebra.inclusion (wideStageValues_mono h)) ((aₚ).apply_symm_apply v))).symm
  rw [hy]
  have hxy := hChart pᵣ tᵣ hpᵣ htᵣ hptᵣ x
  rw [ramifiedMarkedOrdinaryFiberChart_congr_point k₀ (widePVActualStageTorsor P)
      (ramifiedMarkedPoint_pullback k₀ hpr pᵣ hpᵣ) hp₀ hpull,
    ramifiedMarkedOrdinaryFiberChart_congr_point k₀ (widePVActualStageTorsor U)
      (ramifiedMarkedPoint_pullback k₀ hqr tᵣ htᵣ) ht₀ htull] at hxy
  exact hxy

end

end EValuesFactorization
