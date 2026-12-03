import EValuesFactorization.WidePVGroupTransition
import EValuesFactorization.ActualCoverStage
import EValuesFactorization.CoverGroupCoordinates

/-! A realized relative cover gives a quotient of the actual PV group. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀
local notation "A₀" => subfieldEntireFunctionAlgebra kL
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀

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

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

private theorem exists_coverHopfEmbedding_of_coordinateEquivs
    {k H A B C : Type} [Field k] [CommRing H] [CommRing A] [CommRing B] [CommRing C]
    [Bialgebra k H] [Bialgebra k A] [Bialgebra k B] [Bialgebra k C]
    (f : H →ₐc[k] B) (hf : Function.Injective f) (e : A ≃ₐc[k] B) (g : A ≃ₐc[k] C) :
    ∃ j : H →ₐc[k] C, Function.Injective j :=
  ⟨g.toBialgHom.comp (e.symm.toBialgHom.comp f), g.injective.comp (e.symm.injective.comp hf)⟩

section CommonDegree

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι A₀} (U : RamifiedFundamental F Y) {q : ℕ} (hq : 0 < q)

local notation "S" => wideFrobeniusAlgebra F
local notation "dS" => wideCommonRamificationDerivation S q hq (wideFrobeniusAlgebra_stable F)
local notation "dQ" => ramifiedLogEulerDerivation k₀ q

set_option maxHeartbeats 3500000 in
/-- A differential injection of a cover into an actual stage induces an
injection of the cover's Hopf coordinates into those of the original stage. -/
theorem exists_widePVHopfEmbedding_of_coverEmbedding
    (hDegree : U.degree ∣ q)
    {A H : Type} [CommRing A] [CommRing H] [Algebra k₀ A] [Algebra (Q q) A]
    [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (dQ b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (f : A →ₐ[Q q] P q S) (hf : Function.Injective f)
    (hF : ∀ a, dS (f a) = f (D a)) :
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : H →ₐc[k₀] widePVGroup U, Function.Injective j := by
  letI : Nontrivial (P q S) := (wideCommonRamification_isDomain S q hq).toNontrivial
  letI : Nontrivial A := f.toRingHom.domain_nontrivial
  letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
  letI := widePVActualStageHopf U
  let hS := wideFrobeniusAlgebra_stable F
  let hConsts := wideCommonRamification_constants S q hq hS
  have hdS (b : Q q) : dS (algebraMap (Q q) (P q S) b) = algebraMap (Q q) (P q S) (dQ b) :=
    wideCommonRamificationDerivation_right S q hq hS b
  let hdU := Nat.pos_of_ne_zero U.positive
  letI : Module.FaithfullyFlat (Q q) (P q S) :=
    ramifiedRelativeStage_refinement_faithfullyFlat k₀ hDegree (widePVActualStageTorsor U)
  obtain ⟨mS, eS, _⟩ := exists_ramifiedRelativeRefinementHopfEquiv k₀ hDegree hdU hq
    (wideStageEulerDerivation S hS) (wideStageEulerDerivation_algebraMap S hS)
    (widePVActualStageTorsor U) (widePVActualStageTorsor_differential U) hConsts
  let V := pvConstantAlgebra dQ dS hdS
  letI : CommRing V := V.toCommRing
  letI : Algebra k₀ V := V.algebra
  letI := pvConstantHopfAlgebra dQ dS hdS mS hConsts
  obtain ⟨g, hg, _⟩ := exists_coverHopfToPVConstants X dQ D dS hD hdS hX mS hConsts f hf hF
  exact exists_coverHopfEmbedding_of_coordinateEquivs g hg eS (widePVActualStageGroupEquiv U)

/-- A differential injection of a cover torsor into an actual stage at a common
ramification induces a quotient of the original stage group, surjective on
algebraic points. -/
theorem exists_widePVGroupQuotient_of_coverEmbedding
    (hDegree : U.degree ∣ q)
    {A H : Type} [CommRing A] [CommRing H] [Algebra k₀ A] [Algebra (Q q) A]
    [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (dQ b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (f : A →ₐ[Q q] P q S) (hf : Function.Injective f)
    (hF : ∀ a, dS (f a) = f (D a)) :
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : H →ₐc[k₀] widePVGroup U, Function.Injective j ∧
      Function.Surjective (fun p : widePVGroup U →ₐ[k₀] k₀ => p.comp (j : H →ₐ[k₀] widePVGroup U)) := by
  have hEmbedding := exists_widePVHopfEmbedding_of_coverEmbedding
    (F := F) (Y := Y) U (q := q) hq hDegree (A := A) (H := H) X D hD hX f hf hF
  rcases hEmbedding with ⟨j, hj⟩
  letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
  letI : Algebra.FiniteType k₀ H := X.group_finiteType
  letI : Algebra.FiniteType k₀ (widePVGroup U) := widePVGroup_finiteType U
  letI : IsDomain (widePVGroup U) := widePVGroup_isDomain U
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  exact ⟨j, hj, hopfPointRestriction_surjective_of_injective (k := k₀) (H := widePVGroup U) j hj⟩

/-- Refining the ramification of a differential cover embedding preserves its
group. Thus a cover embeds at any positive degree before comparing it with the
degree of the host Frobenius frame. -/
theorem exists_widePVGroupQuotient_of_coverEmbedding_anyDegree
    {A H : Type} [CommRing A] [CommRing H] [Algebra k₀ A] [Algebra (Q q) A]
    [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (dQ b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (f : A →ₐ[Q q] P q S) (hf : Function.Injective f)
    (hF : ∀ a, dS (f a) = f (D a)) :
    letI : HopfAlgebra k₀ (widePVGroup U) := widePVGroupHopf U
    ∃ j : H →ₐc[k₀] widePVGroup U, Function.Injective j ∧
      Function.Surjective (fun p : widePVGroup U →ₐ[k₀] k₀ => p.comp (j : H →ₐ[k₀] widePVGroup U)) := by
  let r := q * U.degree
  have hr : 0 < r := Nat.mul_pos hq (Nat.pos_of_ne_zero U.positive)
  have hqr : q ∣ r := dvd_mul_right q U.degree
  have hur : U.degree ∣ r := dvd_mul_left U.degree q
  letI := ramifiedRefinementAlgebra k₀ hqr
  letI := ramifiedRefinementGroundTower k₀ hqr
  letI : Module.Free (Q q) (Q r) := ramifiedLogBaseRefinement_free k₀ hqr hq hr
  let hS := wideFrobeniusAlgebra_stable F
  let δ := ramifiedLogEulerDerivation k₀ r
  let hδ := ramifiedRefinementEulerDerivation k₀ hqr hq hr
  let hBase (b : Q q) : dS (algebraMap (Q q) (P q S) b) = algebraMap (Q q) (P q S) (dQ b) :=
    wideCommonRamificationDerivation_right S q hq hS b
  let D' := pvBaseChangeDerivation dQ D hD δ hδ
  let dStage := pvBaseChangeDerivation dQ dS hBase δ hδ
  let u := Algebra.TensorProduct.map (AlgHom.id (Q r) (Q r)) f
  let e := ramifiedRelativeBaseChangeEquiv k₀ hqr («S» := S)
  let g := e.toAlgHom.comp u
  have hu : Function.Injective u := pvBaseChangeMap_injective f hf
  have hU (a : Q r ⊗[Q q] A) : dStage (u a) = u (D' a) :=
    mixedRelativeTensorDerivation_map dQ δ D δ dS hδ hD hδ hBase (AlgHom.id (Q q) (Q r)) f
      (fun _ => rfl) hF a
  have hG (a : Q r ⊗[Q q] A) :
      wideCommonRamificationDerivation S r hr hS (g a) = g (D' a) :=
    (ramifiedRelativeBaseChangeEquiv_differential k₀ hqr hq hr
      (wideStageEulerDerivation S hS) (wideStageEulerDerivation_algebraMap S hS) (u a)).trans
      (congrArg e (hU a))
  exact exists_widePVGroupQuotient_of_coverEmbedding U hr hur (X.baseChange (A := Q r)) D'
    (pvBaseChangeDerivation_algebraMap dQ D hD δ hδ)
    (affineTorsorBaseChange_coaction_differential X dQ D hD hX δ hδ) g (e.injective.comp hu) hG

end CommonDegree

open scoped LaurentSeries

set_option maxHeartbeats 3500000 in
/-- A relative cover whose formal generators admit Laurent E-prefactors is a
group quotient in a later actual Frobenius stage. The coefficient algebra can
be the broad Laurent algebra or the embedded strict Laurent algebra. -/
theorem exists_actualCoverGroupQuotient_in_tower
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
    (U : ∀ n, RamifiedFundamental (F n) 0)
    (hFC : ∀ n, wideFrobeniusAlgebra (F n) ≤ C)
    (hMono : Monotone (fun n => wideFrobeniusAlgebra (F n)))
    (hCover : ∀ a : C, ∃ n, (a : WidePunctured) ∈ wideFrobeniusAlgebra (F n))
    {A H : Type} [CommRing A] [CommRing H] [Algebra k₀ A] [Algebra (Q q) A]
    [IsScalarTower k₀ (Q q) A] [HopfAlgebra k₀ H]
    (X : WideE.AffineHopfTorsor k₀ (Q q) A H) (D : Derivation k₀ A A)
    (hD : ∀ b, D (algebraMap (Q q) A b) = algebraMap (Q q) A (ramifiedLogEulerDerivation k₀ q b))
    (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
    (p : A →ₐ[k₀] RatFunc (LaurentSeries k₀)) (hp : Function.Injective p)
    (hBase : ∀ a : Q q, p (algebraMap (Q q) A a) = wideCommonRamificationRealization C q hq
      (algebraMap (Q q) (P q C) a))
    (hDiff : ∀ x, formalAmbientDerivation q hq.ne' (p x) = p (D x))
    (s : Set A) (hGen : Algebra.adjoin (Q q) s = ⊤)
    (hImage : ∀ x ∈ s, p x ∈ (wideCommonRamificationRealization C q hq).range) (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧
      letI : HopfAlgebra k₀ (widePVGroup (U m)) := widePVGroupHopf (U m)
      ∃ j : H →ₐc[k₀] widePVGroup (U m), Function.Injective j ∧
        Function.Surjective (fun t : widePVGroup (U m) →ₐ[k₀] k₀ =>
          t.comp (j : H →ₐ[k₀] widePVGroup (U m))) := by
  letI : Algebra.FiniteType (Q q) A := X.finiteType
  have hStage := exists_actualCoverStageEmbedding_of_generators (C := C) (q := q) hq
    (fun n => wideFrobeniusAlgebra (F n)) hFC hMono hCover
    (fun n => wideFrobeniusAlgebra_stable (F n)) (A := A) D p hp hBase hDiff s hGen hImage n
  obtain ⟨m, hm, f, hf, _, hF⟩ := hStage
  have hGroup := exists_widePVGroupQuotient_of_coverEmbedding_anyDegree
    (F := F m) (Y := 0) (U m) (q := q) hq (A := A) (H := H) X D hD hX f hf hF
  exact ⟨m, hm, hGroup⟩

end

end EValuesFactorization
