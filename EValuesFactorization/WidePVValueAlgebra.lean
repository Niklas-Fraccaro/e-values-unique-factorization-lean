import EValuesFactorization.WidePVGroup
import EValuesFactorization.WideFrobeniusCofinality
import EValuesFactorization.StrictFrobeniusCofinality
import EValuesFactorization.WideStageValues
import EValuesFactorization.WideCommonRamification
import EValuesFactorization.Units

/-! The ordinary PV fibers form embedded finite value algebras in the wide class. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE Matrix TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL
local notation "R₀" => LaurentPolynomial k₀

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀} (P : RamifiedFundamental F Y)

local instance widePVValueAlgebraCandidateRing : CommRing P.candidate := P.candidate.toCommRing
local instance widePVValueGroundAlgebra : Algebra kL (wideStageValues (wideFrobeniusAlgebra F)) :=
  (wideStageValues (wideFrobeniusAlgebra F)).algebra

local notation "S₀" => (wideFrobeniusAlgebra F : Type)

attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorAlgebra wideCommonPrefactorModule
attribute [local instance 3500] wideCommonTensorRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring

/-- The literal complex image of a broad ordinary fiber is its Laurent stage's value algebra. -/
theorem widePVFiberEmbedding_range :
    Set.range (fun x => (widePVFiberEmbedding P x : ℂ)) = wideStageValues (wideFrobeniusAlgebra F) := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (widePVFiberEquiv P x)
    exact ⟨s, s.property, by
      change (wideStageEvaluation (wideFrobeniusAlgebra F) s : ℂ) = _
      change _ = (wideStageFiberEmbedding (wideFrobeniusAlgebra F) (wideFrobeniusAlgebra_stable F)
        (widePVFiberEquiv P x) : ℂ)
      rw [← hs]
      rfl⟩
  · rintro ⟨f, hf, rfl⟩
    let s : wideFrobeniusAlgebra F := ⟨f, hf⟩
    refine ⟨(widePVFiberEquiv P).symm (Ideal.Quotient.mk _ s), ?_⟩
    change (wideStageFiberEmbedding (wideFrobeniusAlgebra F) (wideFrobeniusAlgebra_stable F)
      (widePVFiberEquiv P ((widePVFiberEquiv P).symm (Ideal.Quotient.mk _ s))) : ℂ) = _
    rw [RingEquiv.apply_symm_apply]
    rfl

/-- The ordinary PV fiber with its actual numerical image. -/
def widePVFiberValueRingEquiv :
    (P.candidate ⧸ widePVFiberIdeal P) ≃+* wideStageValues (wideFrobeniusAlgebra F) := by
  let g := WideE.valueSubring.subtype.comp (widePVFiberEmbedding P)
  let j : _ →+* wideStageValues (wideFrobeniusAlgebra F) :=
    g.codRestrict (wideStageValues (wideFrobeniusAlgebra F)).toSubring fun x => by
      change (widePVFiberEmbedding P x : ℂ) ∈ (wideStageValues (wideFrobeniusAlgebra F) : Set ℂ)
      rw [← widePVFiberEmbedding_range P]
      exact ⟨x, rfl⟩
  apply RingEquiv.ofBijective j
  constructor
  · intro x y h
    apply widePVFiberEmbedding_injective P
    apply Subtype.ext
    exact congrArg (fun a : wideStageValues (wideFrobeniusAlgebra F) => (a : ℂ)) h
  · intro a
    have ha : (a : ℂ) ∈ Set.range (fun x => (widePVFiberEmbedding P x : ℂ)) := by
      rw [widePVFiberEmbedding_range P]
      exact a.property
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, Subtype.ext hx⟩

/-- Specialization identifies the ordinary fiber with its embedded value
algebra by an algebra equivalence over the algebraic coefficient field. -/
def widePVFiberValueAlgEquiv :
    (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[kL] wideStageValues (wideFrobeniusAlgebra F) where
  toRingEquiv := widePVFiberValueRingEquiv P
  commutes' c := by
    let s : S₀ := ⟨algebraMap WideE.AlgebraicComplex WidePunctured c,
      ((wideFrobeniusAlgebra F).restrictScalars WideE.AlgebraicComplex).algebraMap_mem c⟩
    let x := wideRamifiedStageEquiv P (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree))
    have hx : x = algebraMap kL P.candidate c := by
      apply Subtype.ext
      change (wideRamifiedStageEquiv P (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree))).val = _
      rw [wideRamifiedStageEquiv_coe, wideRamifiedStageMap_scalar]
      exact (wideRamifiedTaylor P.degree P.positive).commutes c
    apply Subtype.ext
    change (widePVFiberEmbedding P (Ideal.Quotient.mk _ (algebraMap kL P.candidate c)) : ℂ) = c
    rw [← hx]
    exact congrArg (fun a : WideE.valueSubring => (a : ℂ)) (widePVFiberEmbedding_prefactor P s)

/-- The finite value algebra is the coordinate algebra of the connected relative PV group. -/
def widePVValueAlgEquiv : wideStageValues (wideFrobeniusAlgebra F) ≃ₐ[kL] widePVGroup P :=
  (widePVFiberValueAlgEquiv P).symm.trans (widePVFiberChart P)

/-- The coordinate algebra of the actual relative group has its numerical embedding in `ℂ`. -/
def widePVGroupNumerical (e : (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[kL] widePVGroup P) :
    widePVGroup P →ₐ[kL] ℂ :=
  (wideStageValues (wideFrobeniusAlgebra F)).val.comp
    ((widePVFiberValueAlgEquiv P).toAlgHom.comp e.symm.toAlgHom)

theorem widePVGroupNumerical_injective (e : (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[kL] widePVGroup P) :
    Function.Injective (widePVGroupNumerical P e) :=
  Subtype.val_injective.comp ((widePVFiberValueAlgEquiv P).injective.comp e.symm.injective)

theorem widePVGroupNumerical_chart (e : (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[kL] widePVGroup P)
    (x : P.candidate ⧸ widePVFiberIdeal P) :
    widePVGroupNumerical P e (e x) = (widePVFiberEmbedding P x : ℂ) := by
  change (widePVFiberEmbedding P (e.symm (e x)) : ℂ) = _
  rw [e.symm_apply_apply]

theorem widePVGroupNumerical_unit (e : (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[kL] widePVGroup P)
    (u : (widePVGroup P)ˣ) : WideE.IsAlgebraicScalarExp (widePVGroupNumerical P e (u : widePVGroup P)) := by
  let g : widePVGroup P →+* WideE.valueSubring :=
    (widePVFiberEmbedding P).comp e.symm.toRingHom
  exact (WideE.isUnit_valueSubring_iff_algebraicScalarExp (g (u : widePVGroup P))).mp (u.isUnit.map g)

private theorem zeroFrameRelation (F : BroadArithmeticFrame ι) :
    Stage17ActualEulerFrameRelation kL F.system 0 (0 : Matrix ι ι A₀) := by
  intro z i j
  have hzero (a b : ι) : ((0 : Matrix ι ι A₀) a b).val.val = (0 : ℂ → ℂ) := rfl
  simp [hzero]

/-- The wide value algebra is exhausted by the embedded ordinary fibers
of an increasing sequence of actual broad prefactor algebras. -/
theorem exists_widePVValueTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (P : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
        ∀ a : WideE.valueSubring, ∃ n, ∃ x, widePVFiberEmbedding (P n) x = a := by
  classical
  obtain ⟨d, F, hinclusion, hcover⟩ := exists_wideFrobeniusTower
  let P n := Classical.choice ((F n).exists_ramifiedFundamental 0 (zeroFrameRelation (F n)))
  refine ⟨d, F, P, hinclusion, fun a => ?_⟩
  obtain ⟨f, hf⟩ := wideLaurentEvaluation_surjective a
  obtain ⟨n, hn⟩ := hcover f
  have ha : (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n)) := ⟨f, hn, congrArg Subtype.val hf⟩
  have hrange : (a : ℂ) ∈ Set.range (fun x => (widePVFiberEmbedding (P n) x : ℂ)) := by
    rw [widePVFiberEmbedding_range (P n)]
    exact ha
  obtain ⟨x, hx⟩ := hrange
  exact ⟨n, x, Subtype.ext hx⟩

/-- The strict value algebra is exhausted by the embedded ordinary fibers
of an increasing sequence of actual strict prefactor algebras. -/
theorem exists_strictPVValueTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, Stage27ArithmeticFrame kL (Fin (d n)))
      (P : ∀ n, RamifiedFundamental (strictFrame_toBroad (F n)) 0),
      Monotone (fun n => wideFrobeniusAlgebra (strictFrame_toBroad (F n))) ∧
        ∀ a : strictEValueSubring, ∃ n, ∃ x, strictPVFiberEmbedding (P n) x = a := by
  classical
  obtain ⟨d, F, hinclusion, hcover⟩ := exists_strictFrobeniusTower
  let G n := strictFrame_toBroad (F n)
  let P n := Classical.choice ((G n).exists_ramifiedFundamental 0 (zeroFrameRelation (G n)))
  refine ⟨d, F, P, hinclusion, fun a => ?_⟩
  obtain ⟨f, hf, heval⟩ := (strictEValue_iff_at_one _).mp a.property
  let u : strictInWideLaurent := ⟨restrictWide (isWideEFunction_of_strict hf),
    ⟨f, hf, 0, fun z => by simp⟩⟩
  obtain ⟨n, hn⟩ := hcover u
  have hrange : (a : ℂ) ∈ Set.range (fun x => (widePVFiberEmbedding (P n) x : ℂ)) := by
    rw [widePVFiberEmbedding_range (P n)]
    exact ⟨u.val, hn, heval⟩
  obtain ⟨x, hx⟩ := hrange
  exact ⟨n, x, Subtype.ext hx⟩

end

end EValuesFactorization
