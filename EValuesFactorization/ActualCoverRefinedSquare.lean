import EValuesFactorization.CoverGroupInclusionSquare
import EValuesFactorization.CoverRefinedCoaction
import EValuesFactorization.CoverNativeCoaction
import EValuesFactorization.CoverBaseChangeNaturality
import EValuesFactorization.CoverMarkedStageComparison
import EValuesFactorization.ActualCoverNumericalTransition
import EValuesFactorization.WidePVChosenRefinedCoordinates

/-! A realized cover preserves the old quotient through the common ramification. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries Matrix

section Constants

variable {k B A : Type} [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  (dB : Derivation k B B) (dA : Derivation k A A)
  (hA : ∀ a, dA (algebraMap B A a) = algebraMap B A (dB a))

private abbrev coverConstantsRing : CommRing (pvConstantAlgebra dB dA hA) :=
  (pvConstantAlgebra dB dA hA).toCommRing

private abbrev coverConstantsAlgebra : Algebra k (pvConstantAlgebra dB dA hA) :=
  (pvConstantAlgebra dB dA hA).algebra

end Constants

private theorem coverHopfRestriction_comp_symm
    {k H K J : Type} [CommRing k] [CommRing H] [CommRing K] [CommRing J]
    [Bialgebra k H] [Bialgebra k K] [Bialgebra k J]
    (e : H ≃ₐc[k] K) (f : H →ₐc[k] J) :
    ((f.comp e.symm.toBialgHom : K →ₐc[k] J) : K →ₐ[k] J).comp e.toAlgEquiv.toAlgHom =
      (f : H →ₐ[k] J) :=
  AlgHom.ext fun a => congrArg f (e.toAlgEquiv.symm_apply_apply a)

private theorem coverTensorMapSquare
    {k S₀ S A₀ A H₀ H J : Type} [CommRing k] [CommRing S₀] [CommRing S]
    [CommRing A₀] [CommRing A] [CommRing H₀] [CommRing H] [CommRing J]
    [Algebra k S₀] [Algebra k S] [Algebra k A₀] [Algebra k A]
    [Algebra k H₀] [Algebra k H] [Algebra k J]
    (j : S₀ →ₐ[k] A₀) (i : S₀ →ₐ[k] S) (inc : A₀ →ₐ[k] A) (f : S →ₐ[k] A)
    (e : H₀ →ₐ[k] H) (π₀ : H₀ →ₐ[k] J) (π : H →ₐ[k] J)
    (hSquare : f.comp i = inc.comp j) (hComp : π.comp e = π₀) (z : S₀ ⊗[k] H₀) :
    Algebra.TensorProduct.map inc (AlgHom.id k J) (Algebra.TensorProduct.map j π₀ z) =
      Algebra.TensorProduct.map f π (Algebra.TensorProduct.map i e z) := by
  have h : (Algebra.TensorProduct.map inc (AlgHom.id k J)).comp (Algebra.TensorProduct.map j π₀) =
      (Algebra.TensorProduct.map f π).comp (Algebra.TensorProduct.map i e) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hSquare, hComp, AlgHom.id_comp]
  exact AlgHom.congr_fun h z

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
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4096

section Transition

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ} {Y₀ : Matrix ι ι A₀} {Y₁ : Matrix κ κ A₀}
  (U₀ : RamifiedFundamental F Y₀) (U₁ : RamifiedFundamental G Y₁)

local notation "S" => wideFrobeniusAlgebra F
local notation "T" => wideFrobeniusAlgebra G
local notation "d₀" => wideStageEulerDerivation S (wideFrobeniusAlgebra_stable F)
local notation "d₁" => wideStageEulerDerivation T (wideFrobeniusAlgebra_stable G)
local notation "hd₀" => wideStageEulerDerivation_algebraMap S (wideFrobeniusAlgebra_stable F)
local notation "hd₁" => wideStageEulerDerivation_algebraMap T (wideFrobeniusAlgebra_stable G)
local notation "X₀" => widePVActualStageTorsor U₀
local notation "X₁" => widePVActualStageTorsor U₁
local notation "C₀" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U₀.degree)
  (wideCommonRamificationDerivation S U₀.degree (Nat.pos_of_ne_zero U₀.positive) (wideFrobeniusAlgebra_stable F))
  (widePVActualStageDerivation_algebraMap U₀)
local notation "C₁" => pvConstantAlgebra (ramifiedLogEulerDerivation k₀ U₁.degree)
  (wideCommonRamificationDerivation T U₁.degree (Nat.pos_of_ne_zero U₁.positive) (wideFrobeniusAlgebra_stable G))
  (widePVActualStageDerivation_algebraMap U₁)
/-- Refining the realized lift and the old inclusion by the same degree gives
an injective Hopf lift whose restriction is the marked transition of the
original actual stages. -/
theorem exists_widePVGroupQuotient_over_lowerEmbedding
    {q : ℕ} (hq : 0 < q) (hOld : U₀.degree ∣ q) (hST : S ≤ T)
    {A H : Type} [CommRing A] [CommRing H] [Algebra k₀ A] [Algebra (Q q) A]
    [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (j : P q S →ₐ[Q q] A) (f : A →ₐ[Q q] P q T) (hf : Function.Injective f)
    (hF : ∀ a, wideCommonRamificationDerivation T q hq (wideFrobeniusAlgebra_stable G) (f a) = f (D a))
    (hSquare : f.comp j = ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion hST)) :
    letI : HopfAlgebra k₀ (widePVGroup U₀) := widePVGroupHopf U₀
    letI : HopfAlgebra k₀ (widePVGroup U₁) := widePVGroupHopf U₁
    letI := widePVActualStageHopf U₀
    let j₀ := (j.restrictScalars k₀).comp
      ((ramifiedRelativeStageRefinement k₀ hOld (AlgHom.id R₀ S)).restrictScalars k₀)
    ∀ (π : widePVGroup U₀ →ₐc[k₀] H),
      (∀ a, X.coaction (j₀ a) = Algebra.TensorProduct.map j₀
        (π.comp (widePVActualStageGroupEquiv U₀).toBialgHom : _ →ₐ[k₀] H) ((X₀).coaction a)) →
      ∃ (t : widePVGroup U₀ →ₐc[k₀] widePVGroup U₁) (v : H →ₐc[k₀] widePVGroup U₁),
        Function.Injective v ∧ v.comp π = t ∧ IsWidePVNumericalTransition U₀ U₁ hST t := by
  letI : HopfAlgebra k₀ (widePVGroup U₀) := widePVGroupHopf U₀
  letI : HopfAlgebra k₀ (widePVGroup U₁) := widePVGroupHopf U₁
  letI : CommRing C₀ := actualPVConstantsRing U₀
  letI : Algebra k₀ C₀ := actualPVConstantsAlgebra U₀
  letI : CommRing C₁ := actualPVConstantsRing U₁
  letI : Algebra k₀ C₁ := actualPVConstantsAlgebra U₁
  letI := widePVActualStageHopf U₀
  letI := widePVActualStageHopf U₁
  intro j₀ π hπ
  let r := q * U₁.degree
  let h₁ := Nat.pos_of_ne_zero U₁.positive
  have hr : 0 < r := Nat.mul_pos hq h₁
  have hqr : q ∣ r := dvd_mul_right q U₁.degree
  have h₁r : U₁.degree ∣ r := dvd_mul_left U₁.degree q
  have h₀r : U₀.degree ∣ r := dvd_trans hOld hqr
  let hp := Nat.pos_of_ne_zero U₀.positive
  letI := ramifiedRefinementAlgebra k₀ hqr
  letI := ramifiedRefinementGroundTower k₀ hqr
  letI : Module.Free (Q q) (Q r) := ramifiedLogBaseRefinement_free k₀ hqr hq hr
  letI : Nontrivial (P r S) := (wideCommonRamification_isDomain S r hr).toNontrivial
  letI : Nontrivial (P r T) := (wideCommonRamification_isDomain T r hr).toNontrivial
  let eS := ramifiedRelativeBaseChangeEquiv k₀ hqr («S» := S)
  let eT := ramifiedRelativeBaseChangeEquiv k₀ hqr («S» := T)
  let A' := Q r ⊗[Q q] A
  let DQ := ramifiedLogEulerDerivation k₀ r
  let DS := ramifiedRelativeStageEulerDerivation k₀ hr d₀ hd₀
  let DT := ramifiedRelativeStageEulerDerivation k₀ hr d₁ hd₁
  let hS := ramifiedRelativeStageEulerDerivation_right k₀ hr d₀ hd₀
  let hT := ramifiedRelativeStageEulerDerivation_right k₀ hr d₁ hd₁
  let cS := wideCommonRamification_constants S r hr (wideFrobeniusAlgebra_stable F)
  let cT := wideCommonRamification_constants T r hr (wideFrobeniusAlgebra_stable G)
  let s := ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion hST)
  let hDiff := wideCommonRamificationInclusion_differential hST r hr
    (wideFrobeniusAlgebra_stable F) (wideFrobeniusAlgebra_stable G)
  let hBase := ramifiedRefinementEulerDerivation k₀ hqr hq hr
  let D' := pvBaseChangeDerivation (ramifiedLogEulerDerivation k₀ q) D hD DQ hBase
  let j' := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) j
  let f' := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) f
  let b := eT.toAlgHom.comp f'
  have hB : Function.Injective b := eT.injective.comp (pvBaseChangeMap_injective f hf)
  letI : Nontrivial A' := b.toRingHom.domain_nontrivial
  let dStage := wideCommonRamificationDerivation T q hq (wideFrobeniusAlgebra_stable G)
  let hStage := wideCommonRamificationDerivation_right T q hq (wideFrobeniusAlgebra_stable G)
  have hD' (a : A') :
      (pvBaseChangeDerivation (ramifiedLogEulerDerivation k₀ q) dStage hStage DQ hBase) (f' a) =
        f' (D' a) :=
    mixedRelativeTensorDerivation_map (ramifiedLogEulerDerivation k₀ q) DQ D DQ dStage
      hBase hD hBase hStage (AlgHom.id (Q q) (Q r)) f (fun _ => rfl) hF a
  have hDb (a : A') : DT (b a) = b (D' a) :=
    (ramifiedRelativeBaseChangeEquiv_differential k₀ hqr hq hr d₁ hd₁ (f' a)).trans
      (congrArg eT (hD' a))
  have hRefined : b.comp j' = s.comp eS.toAlgHom :=
    ramifiedRelativeBaseChangeEquiv_over_lower k₀ hqr (Subalgebra.inclusion hST) j f hSquare
  let KS := pvConstantAlgebra DQ DS hS
  let KT := pvConstantAlgebra DQ DT hT
  letI : CommRing KS := coverConstantsRing DQ DS hS
  letI : CommRing KT := coverConstantsRing DQ DT hT
  letI : Algebra k₀ KS := coverConstantsAlgebra DQ DS hS
  letI : Algebra k₀ KT := coverConstantsAlgebra DQ DT hT
  let mS := widePVActualStageRefinedMultiplication_bijective U₀ hr h₀r
  letI : HopfAlgebra k₀ KS := pvConstantHopfAlgebra DQ DS hS mS cS
  let e₀ : C₀ ≃ₐc[k₀] KS :=
    widePVActualStageRefinementHopfEquiv U₀ hr h₀r
  have he₀ := widePVActualStageRefinementHopfEquiv_chart U₀ hr h₀r
  let mT := widePVActualStageRefinedMultiplication_bijective U₁ hr h₁r
  letI : HopfAlgebra k₀ KT := pvConstantHopfAlgebra DQ DT hT mT cT
  let e₁ : C₁ ≃ₐc[k₀] KT :=
    widePVActualStageRefinementHopfEquiv U₁ hr h₁r
  have he₁ := widePVActualStageRefinementHopfEquiv_chart U₁ hr h₁r
  let Xr := ramifiedRefinedPVTorsor k₀ h₀r hr d₀ hd₀ X₀ mS cS e₀.toAlgEquiv
  let Yr := ramifiedRefinedPVTorsor k₀ h₁r hr d₁ hd₁ X₁ mT cT e₁.toAlgEquiv
  let g := pvConstantBialgMap DQ DS DT hS hT s hDiff mS mT cS cT
  let gAlg := pvConstantMap DQ DS DT hS hT s hDiff
  have hg (x : P r S) : Yr.coaction (s x) =
      Algebra.TensorProduct.map (s.restrictScalars k₀) gAlg (Xr.coaction x) :=
    AlgHom.congr_fun (pvConstantMap_coaction DQ DS DT hS hT s hDiff mS mT) x
  let X' := X.baseChange (A := Q r)
  let π₀ := π.comp (widePVActualStageGroupEquiv U₀).toBialgHom
  let πr := π₀.comp e₀.symm.toBialgHom
  let jR := j'.comp eS.symm.toAlgHom
  let iOld := (ramifiedRelativeStageRefinement k₀ h₀r (AlgHom.id R₀ S)).restrictScalars k₀
  let inc := (Algebra.TensorProduct.includeRight : A →ₐ[Q q] A').restrictScalars k₀
  have hjR : b.comp jR = s := by
    apply AlgHom.ext
    intro x
    exact (AlgHom.congr_fun hRefined (eS.symm x)).trans (congrArg s (eS.apply_symm_apply x))
  have hRight : (jR.restrictScalars k₀).comp iOld = inc.comp j₀ := by
    apply AlgHom.ext
    intro x
    let y := ramifiedRelativeStageRefinement k₀ hOld (AlgHom.id R₀ S) x
    have h := (ramifiedRelativeBaseChangeEquiv_includeRight k₀ hqr y).trans
      (DFunLike.congr_fun (ramifiedRelativeStageRefinement_comp k₀ hp hOld hqr) x)
    have he : eS.symm (iOld x) = (1 : Q r) ⊗ₜ[Q q] y :=
      eS.injective ((eS.apply_symm_apply _).trans h.symm)
    change j' (eS.symm (iOld x)) = (1 : Q r) ⊗ₜ[Q q] j y
    rw [he, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hOldCoact (x : P U₀.degree S) : Xr.coaction (iOld x) =
      Algebra.TensorProduct.map iOld e₀.toAlgEquiv.toAlgHom ((X₀).coaction x) :=
    ramifiedRefinedPVTorsor_coaction_native k₀ h₀r hr d₀ hd₀ X₀ mS cS e₀.toAlgEquiv he₀ x
  have hLiftCoact (a : A) : X'.coaction (inc a) =
      Algebra.TensorProduct.map inc (AlgHom.id k₀ H) (X.coaction a) := by
    refine affineCoaction_transport_baseChange X (AlgEquiv.refl (R := Q r) (A₁ := A'))
      X'.coaction (AlgHom.id k₀ H)
      inc (fun _ => rfl) ?_ a
    intro z
    change X'.coaction z = Algebra.TensorProduct.map (AlgHom.id k₀ A') (AlgHom.id k₀ H) (X'.coaction z)
    rw [Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hGroup : (πr : KS →ₐ[k₀] H).comp e₀.toAlgEquiv.toAlgHom = (π₀ : C₀ →ₐ[k₀] H) :=
    coverHopfRestriction_comp_symm e₀ π₀
  let pushOld := Algebra.TensorProduct.map inc (AlgHom.id k₀ H)
  let liftOld := Algebra.TensorProduct.map j₀ (π₀ : C₀ →ₐ[k₀] H)
  let pushRefined := Algebra.TensorProduct.map (jR.restrictScalars k₀) (πr : KS →ₐ[k₀] H)
  let refineOld := Algebra.TensorProduct.map iOld e₀.toAlgEquiv.toAlgHom
  have hπR₀ (x : P U₀.degree S) : X'.coaction (jR (iOld x)) =
      Algebra.TensorProduct.map (jR.restrictScalars k₀) (πr : KS →ₐ[k₀] H) (Xr.coaction (iOld x)) := by
    have hMove : jR (iOld x) = inc (j₀ x) := AlgHom.congr_fun hRight x
    have hπx := hπ x
    have hTensor := coverTensorMapSquare j₀ iOld inc (jR.restrictScalars k₀) e₀.toAlgEquiv.toAlgHom
      (π₀ : C₀ →ₐ[k₀] H) (πr : KS →ₐ[k₀] H) hRight hGroup ((X₀).coaction x)
    calc
      _ = X'.coaction (inc (j₀ x)) := congrArg X'.coaction hMove
      _ = pushOld (X.coaction (j₀ x)) := hLiftCoact _
      _ = pushOld (liftOld ((X₀).coaction x)) := congrArg pushOld hπx
      _ = pushRefined (refineOld ((X₀).coaction x)) := hTensor
      _ = _ := congrArg pushRefined (hOldCoact x).symm
  have hπR := coverCoaction_eq_of_refinement h₀r Xr X' jR πr hπR₀
  have hDBase := pvBaseChangeDerivation_algebraMap (ramifiedLogEulerDerivation k₀ q) D hD DQ hBase
  have hDX := affineTorsorBaseChange_coaction_differential X (ramifiedLogEulerDerivation k₀ q) D hD hX DQ hBase
  have hDY := inverseMultiplicationCoaction_differential DQ DT hT mT
  let hopfLift := exists_coverHopfEmbedding_over_inclusion (k := k₀) («Q» := Q r)
    («S» := P r S) (A := A') («T» := P r T) (K := KS) (H := H) (J := KT)
    Xr X' Yr b jR s πr g hjR hπR hg DQ D' DT hDBase hT hDX hDY cT hB hDb
  let v := Classical.choose hopfLift
  have hv := (Classical.choose_spec hopfLift).1
  have hvSq := (Classical.choose_spec hopfLift).2
  let l := (widePVActualStageGroupEquiv U₁).toBialgHom.comp e₁.symm.toBialgHom
  let t₀ := (e₀.toBialgHom.comp (widePVActualStageGroupEquiv U₀).symm.toBialgHom)
  let t := l.comp (g.comp t₀)
  let w := l.comp v
  refine ⟨t, w, (widePVActualStageGroupEquiv U₁).injective.comp (e₁.symm.injective.comp hv), ?_, ?_⟩
  · apply BialgHom.ext
    intro x
    have hx := DFunLike.congr_fun hvSq (t₀ x)
    have hcancel₀ := e₀.toAlgEquiv.symm_apply_apply ((widePVActualStageGroupEquiv U₀).symm x)
    have hcancel₁ := (widePVActualStageGroupEquiv U₀).toAlgEquiv.apply_symm_apply x
    change v (π₀ (e₀.symm (t₀ x))) = g (t₀ x) at hx
    exact congrArg l ((congrArg (v ∘ π) hcancel₁).symm.trans
      ((congrArg (v ∘ π₀) hcancel₀).symm.trans hx))
  · let γ := fun a => e₁.symm (g (e₀ a))
    refine isWidePVNumericalTransition_of_commonDegreeMarked U₀ U₁ hST h₀r h₁r γ t ?_ ?_
    · intro a
      exact (congrArg (fun z => l (g (e₀ z)))
        ((widePVActualStageGroupEquiv U₀).toAlgEquiv.symm_apply_apply a)).symm
    · exact ramifiedCommonDegreeMarkedChart_eq_of_coordinateEquivs k₀ h₀r h₁r hr
        d₀ d₁ hd₀ hd₁ X₀ X₁ cS cT mS mT e₀ e₁ he₀ he₁ s hDiff

end Transition

end EValuesFactorization
