import EValuesFactorization.ActualCoverRefinedSquare
import EValuesFactorization.ProperCoverGroupSquare
import EValuesFactorization.ProperCoverBaseChangeCoaction

/-! The proper adjoint quotient in the common ramification of actual stages. -/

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
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure widePVGroupCoordinateRing
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction
attribute [local instance 3500] actualPVTensorSquareRing
attribute [local instance 4000] actualPVTensorSquareSemiring
attribute [local instance 3000] actualPVConstantsRing actualPVConstantsAlgebra originalPVConstantsAlgebra

section Constants

variable {k B A : Type} [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  (dB : Derivation k B B) (dA : Derivation k A A)
  (hA : ∀ a, dA (algebraMap B A a) = algebraMap B A (dB a))

private abbrev properCoverConstantsRing : CommRing (pvConstantAlgebra dB dA hA) :=
  (pvConstantAlgebra dB dA hA).toCommRing

private abbrev properCoverConstantsAlgebra : Algebra k (pvConstantAlgebra dB dA hA) :=
  (pvConstantAlgebra dB dA hA).algebra

end Constants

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

set_option maxHeartbeats 5700000 in
set_option synthInstance.maxHeartbeats 85000 in
set_option maxRecDepth 4096 in
/-- The realized upper connected cover agrees with the native numerical
stage transition on the prescribed proper lower group coordinates. -/
theorem exists_widePVGroupQuotient_over_properLower
    {q : ℕ} (hq : 0 < q) (hOld : U₀.degree ∣ q) (hST : S ≤ T)
    {L A K H : Type} [CommRing L] [CommRing A] [CommRing K] [CommRing H]
    [Algebra k₀ L] [Algebra (Q q) L] [IsScalarTower k₀ (Q q) L]
    [Algebra k₀ A] [Algebra (Q q) A] [IsScalarTower k₀ (Q q) A]
    [HopfAlgebra k₀ K] [HopfAlgebra k₀ H]
    (Z : AffineHopfTorsor k₀ (Q q) L K) (X : AffineHopfTorsor k₀ (Q q) A H)
    (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (i₀ : L →ₐ[Q q] P q S) (i₁ : L →ₐ[Q q] A)
    (f : A →ₐ[Q q] P q T) (hf : Function.Injective f)
    (hF : ∀ a, wideCommonRamificationDerivation T q hq (wideFrobeniusAlgebra_stable G) (f a) = f (D a))
    (hSquare : f.comp i₁ = (ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion hST)).comp i₀) :
    letI : HopfAlgebra k₀ (widePVGroup U₀) := widePVGroupHopf U₀
    letI : HopfAlgebra k₀ (widePVGroup U₁) := widePVGroupHopf U₁
    letI := widePVActualStageHopf U₀
    ∀ (j₀ : K →ₐc[k₀] widePVGroup U₀) (j₁ : K →ₐc[k₀] H),
      (∀ a, ramifiedRelativeNativeCoaction hOld X₀ (i₀ a) =
        Algebra.TensorProduct.map (i₀.restrictScalars k₀)
          ((widePVActualStageGroupEquiv U₀).symm.toBialgHom.comp j₀ : _ →ₐ[k₀] C₀) (Z.coaction a)) →
      (∀ a, X.coaction (i₁ a) =
        Algebra.TensorProduct.map (i₁.restrictScalars k₀) (j₁ : K →ₐ[k₀] H) (Z.coaction a)) →
      ∃ (t : widePVGroup U₀ →ₐc[k₀] widePVGroup U₁) (v : H →ₐc[k₀] widePVGroup U₁),
        Function.Injective v ∧ v.comp j₁ = t.comp j₀ ∧ IsWidePVNumericalTransition U₀ U₁ hST t := by
  letI : HopfAlgebra k₀ (widePVGroup U₀) := widePVGroupHopf U₀
  letI : HopfAlgebra k₀ (widePVGroup U₁) := widePVGroupHopf U₁
  letI : CommRing C₀ := actualPVConstantsRing U₀
  letI : Algebra k₀ C₀ := actualPVConstantsAlgebra U₀
  letI : CommRing C₁ := actualPVConstantsRing U₁
  letI : Algebra k₀ C₁ := actualPVConstantsAlgebra U₁
  letI := widePVActualStageHopf U₀
  letI := widePVActualStageHopf U₁
  intro j₀ j₁ h₀ h₁
  let r := q * U₁.degree
  let hDeg := Nat.pos_of_ne_zero U₁.positive
  have hr : 0 < r := Nat.mul_pos hq hDeg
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
  let i₀' := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) i₀
  let i₁' := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) i₁
  let u := eS.toAlgHom.comp i₀'
  let incq := ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion hST)
  let incr := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) incq
  have hPull : f'.comp i₁' = incr.comp i₀' := by
    change (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) f).comp
        (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) i₁) =
      (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) incq).comp
        (Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) i₀)
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, hSquare]
  have hSq : b.comp i₁' = s.comp u := by
    change (eT.toAlgHom.comp f').comp i₁' = s.comp (eS.toAlgHom.comp i₀')
    have hNat : eT.toAlgHom.comp incr = s.comp eS.toAlgHom :=
      ramifiedRelativeBaseChangeEquiv_natural k₀ hqr (Subalgebra.inclusion hST)
    rw [AlgHom.comp_assoc, hPull, ← AlgHom.comp_assoc, hNat, AlgHom.comp_assoc]
  let KS := pvConstantAlgebra DQ DS hS
  let KT := pvConstantAlgebra DQ DT hT
  letI : CommRing KS := properCoverConstantsRing DQ DS hS
  letI : CommRing KT := properCoverConstantsRing DQ DT hT
  letI : Algebra k₀ KS := properCoverConstantsAlgebra DQ DS hS
  letI : Algebra k₀ KT := properCoverConstantsAlgebra DQ DT hT
  let mS := widePVActualStageRefinedMultiplication_bijective U₀ hr h₀r
  letI : HopfAlgebra k₀ KS := pvConstantHopfAlgebra DQ DS hS mS cS
  let e₀ : C₀ ≃ₐc[k₀] KS := widePVActualStageRefinementHopfEquiv U₀ hr h₀r
  have he₀ := widePVActualStageRefinementHopfEquiv_chart U₀ hr h₀r
  let mT := widePVActualStageRefinedMultiplication_bijective U₁ hr h₁r
  letI : HopfAlgebra k₀ KT := pvConstantHopfAlgebra DQ DT hT mT cT
  let e₁ : C₁ ≃ₐc[k₀] KT := widePVActualStageRefinementHopfEquiv U₁ hr h₁r
  have he₁ := widePVActualStageRefinementHopfEquiv_chart U₁ hr h₁r
  let Xr := ramifiedRefinedPVTorsor k₀ h₀r hr d₀ hd₀ X₀ mS cS e₀.toAlgEquiv
  let Yr := ramifiedRefinedPVTorsor k₀ h₁r hr d₁ hd₁ X₁ mT cT e₁.toAlgEquiv
  let g := pvConstantBialgMap DQ DS DT hS hT s hDiff mS mT cS cT
  let gAlg := pvConstantMap DQ DS DT hS hT s hDiff
  have hg (x : P r S) : Yr.coaction (s x) =
      Algebra.TensorProduct.map (s.restrictScalars k₀) gAlg (Xr.coaction x) :=
    AlgHom.congr_fun (pvConstantMap_coaction DQ DS DT hS hT s hDiff mS mT) x
  let X' := X.baseChange (A := Q r)
  let Z' := Z.baseChange (A := Q r)
  let t₀ := e₀.toBialgHom.comp (widePVActualStageGroupEquiv U₀).symm.toBialgHom
  let j₀' := t₀.comp j₀
  have h₀' (a : Q r ⊗[Q q] L) : Xr.coaction (u a) =
      Algebra.TensorProduct.map (u.restrictScalars k₀) (j₀' : K →ₐ[k₀] KS) (Z'.coaction a) := by
    letI : SMulCommClass (Q q) k₀ (Q r) := ⟨fun a b z => by
      simp only [Algebra.smul_def]
      ac_rfl⟩
    letI : Algebra k₀ (Q r ⊗[Q q] P q S) :=
      Algebra.TensorProduct.leftAlgebra (R := Q q) («S» := k₀) (A := Q r) (B := P q S)
    letI : IsScalarTower k₀ (Q r) (Q r ⊗[Q q] P q S) :=
      coverLeftTensorGroundTower k₀ (Q q) (Q r) (P q S)
    let α := ramifiedRelativeNativeCoaction hOld X₀
    let φ := (widePVActualStageGroupEquiv U₀).symm.toBialgHom.comp j₀
    have hRefine := ramifiedRelativeNativeCoaction_baseChange hp hOld hqr X₀ Xr.coaction
      e₀.toAlgEquiv.toAlgHom
      (ramifiedRefinedPVTorsor_coaction_native k₀ h₀r hr d₀ hd₀ X₀ mS cS e₀.toAlgEquiv he₀)
    exact coverCoactionBaseChange_comp_map (k := k₀) (A := Q r)
      Z.coaction α Xr.coaction i₀ eS.toAlgHom (φ : K →ₐ[k₀] C₀) e₀.toAlgEquiv.toAlgHom
      h₀ (fun z => hRefine z) a
  have h₁' (a : Q r ⊗[Q q] L) : X'.coaction (i₁' a) =
      Algebra.TensorProduct.map (i₁'.restrictScalars k₀) (j₁ : K →ₐ[k₀] H) (Z'.coaction a) :=
    coverCoactionBaseChange_map (A := Q r) Z.coaction X.coaction i₁ (j₁ : K →ₐ[k₀] H) h₁ a
  have hDBase := pvBaseChangeDerivation_algebraMap (ramifiedLogEulerDerivation k₀ q) D hD DQ hBase
  have hDX := affineTorsorBaseChange_coaction_differential X (ramifiedLogEulerDerivation k₀ q) D hD hX DQ hBase
  have hDY := inverseMultiplicationCoaction_differential DQ DT hT mT
  let hopfLift := exists_coverHopfEmbedding_over_properQuotient (k := k₀) (B := Q r)
    (L := Q r ⊗[Q q] L) («P» := P r S) (A := A') («T» := P r T) (K := K) (G := KS) (H := H) (J := KT)
    Z' Xr X' Yr u i₁' s b j₀' j₁ g hSq h₀' h₁' hg DQ D' DT hDBase hT hDX hDY cT hB hDb
  let v := Classical.choose hopfLift
  have hv := (Classical.choose_spec hopfLift).1
  have hvSq := (Classical.choose_spec hopfLift).2
  let l := (widePVActualStageGroupEquiv U₁).toBialgHom.comp e₁.symm.toBialgHom
  let t := l.comp (g.comp t₀)
  let w := l.comp v
  refine ⟨t, w, (widePVActualStageGroupEquiv U₁).injective.comp (e₁.symm.injective.comp hv), ?_, ?_⟩
  · apply BialgHom.ext
    intro x
    exact congrArg l (DFunLike.congr_fun hvSq x)
  · let γ := fun a => e₁.symm (g (e₀ a))
    refine isWidePVNumericalTransition_of_commonDegreeMarked U₀ U₁ hST h₀r h₁r γ t ?_ ?_
    · intro a
      exact (congrArg (fun z => l (g (e₀ z)))
        ((widePVActualStageGroupEquiv U₀).toAlgEquiv.symm_apply_apply a)).symm
    · exact ramifiedCommonDegreeMarkedChart_eq_of_coordinateEquivs k₀ h₀r h₁r hr
        d₀ d₁ hd₀ hd₁ X₀ X₁ cS cT mS mT e₀ e₁ he₀ he₁ s hDiff

end Transition

end EValuesFactorization
