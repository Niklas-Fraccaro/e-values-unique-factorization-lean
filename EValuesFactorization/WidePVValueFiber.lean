import EValuesFactorization.WideRelativePV
import EValuesFactorization.RamifiedRelativeStage
import LaurentLogBasePointKernel

/-! Realization of the relative tensor model for a broad Frobenius frame. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q₀" => LaurentLogBase k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseTower
attribute [-instance] TensorProduct.leftModule
attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra
    (IntermediateField.toSubfield (algebraicClosure ℚ ℂ)))}

local notation "S₀" => (wideFrobeniusAlgebra F : Type)

local instance (priority := 3000) widePVPrefactorRing : CommRing S₀ := (wideFrobeniusAlgebra F).toCommRing
local instance (priority := 3000) widePVPrefactorAlgebra : Algebra R₀ S₀ := (wideFrobeniusAlgebra F).algebra
local instance (priority := 3000) widePVPrefactorModule : Module R₀ S₀ := widePVPrefactorAlgebra.toModule

local instance (priority := 3500) widePVTensorRing (q : ℕ) :
    CommRing (RamifiedRelativeStage k₀ q S₀) :=
  Algebra.TensorProduct.instCommRing (R := R₀) (A := S₀) (B := RamifiedLogBase k₀ q)

local instance (priority := 4000) widePVTensorNonAssocSemiring (q : ℕ) :
    NonAssocSemiring (RamifiedRelativeStage k₀ q S₀) :=
  (widePVTensorRing (F := F) q).toNonAssocSemiring

local instance (priority := 4000) widePVTensorAdd (q : ℕ) :
    Add (RamifiedRelativeStage k₀ q S₀) :=
  (widePVTensorRing (F := F) q).toAdd

local instance (priority := 4000) widePVTensorMul (q : ℕ) :
    Mul (RamifiedRelativeStage k₀ q S₀) :=
  (widePVTensorRing (F := F) q).toMul

local instance (priority := 4000) widePVTensorRingStructure (q : ℕ) :
    Ring (RamifiedRelativeStage k₀ q S₀) :=
  (widePVTensorRing (F := F) q).toRing

local instance (priority := 4000) widePVTensorSemiring (q : ℕ) :
    Semiring (RamifiedRelativeStage k₀ q S₀) :=
  (widePVTensorRing (F := F) q).toSemiring

local instance widePVValueCandidateRing (P : RamifiedFundamental F Y) : CommRing P.candidate :=
  P.candidate.toCommRing

private theorem tensor_split {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (a : A) (b : B) :
    (a ⊗ₜ[R] b : A ⊗[R] B) = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The ramified base chart with its original Laurent variable and logarithm. -/
def widePVBaseEquiv (q : ℕ) : RamifiedLogBase k₀ q ≃ₐ[k₀] Q₀ :=
  Polynomial.mapAlgEquiv { WideE.KummerExtension.toLaurent k₀ q with commutes' := fun _ => rfl }

private def widePrefactorLaurentTaylor : S₀ →+* LaurentSeries k₀ :=
  wideLaurentTaylor.toRingHom.comp (wideFrobeniusAlgebra F).toSubring.subtype

private theorem widePrefactorLaurentTaylor_coordinate :
    widePrefactorLaurentTaylor (F := F) (algebraMap R₀ S₀ (LaurentPolynomial.T 1)) =
      HahnSeries.single 1 1 :=
  wideLaurentTaylor_coordinate

/-- The relative tensor model maps to the literal formal Laurent–log field. -/
def wideRamifiedStageMap (P : RamifiedFundamental F Y) :
    RamifiedRelativeStage k₀ P.degree S₀ →+* L₀ :=
  ramifiedRelativeSeriesMap k₀ P.degree (Nat.pos_of_ne_zero P.positive) S₀
    (widePrefactorLaurentTaylor (F := F)) (widePrefactorLaurentTaylor_coordinate (F := F))

theorem wideRamifiedStageMap_injective (P : RamifiedFundamental F Y) :
    Function.Injective (wideRamifiedStageMap P) :=
  ramifiedRelativeSeriesMap_injective _ _ _ _ _ _
    (wideLaurentTaylor_injective.comp Subtype.val_injective)

@[simp] theorem wideRamifiedStageMap_scalar (P : RamifiedFundamental F Y) (s : S₀) :
    wideRamifiedStageMap P (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)) =
      wideRamifiedTaylor P.degree P.positive s.val := by
  have hs := ramifiedRelativeSeriesMap_scalar k₀ P.degree (Nat.pos_of_ne_zero P.positive) S₀
    (widePrefactorLaurentTaylor (F := F)) (widePrefactorLaurentTaylor_coordinate (F := F)) s
  rw [RatFunc.algebraMap_C] at hs
  exact hs

@[simp] theorem wideRamifiedStageMap_right (P : RamifiedFundamental F Y)
    (q : RamifiedLogBase k₀ P.degree) :
    wideRamifiedStageMap P ((1 : S₀) ⊗ₜ[R₀] q) =
      algebraMap Q₀ L₀ (widePVBaseEquiv P.degree q) := by
  exact ramifiedRelativeSeriesMap_right _ _ _ _ _ _ (fun a => wideLaurentTaylor_C a) q

private theorem wideRamifiedStageMap_range (P : RamifiedFundamental F Y) :
    (wideRamifiedStageMap P).range = P.candidate.toSubring := by
  let g := wideRamifiedStageMap P
  have hQ := wideRamifiedStageMap_right P
  let Stage := RamifiedRelativeStage k₀ P.degree S₀
  let T : Subalgebra Q₀ L₀ :=
    { g.range.toSubsemiring with
      algebraMap_mem' := fun a => ⟨(1 : S₀) ⊗ₜ[R₀] (widePVBaseEquiv P.degree).symm a,
        (hQ _).trans (congrArg (algebraMap Q₀ L₀) ((widePVBaseEquiv P.degree).apply_symm_apply a))⟩ }
  have hS (s : S₀) : wideRamifiedTaylor P.degree P.positive s.val ∈ P.candidate := by
    rw [wideFrobeniusCandidate_eq_adjoin]
    exact Algebra.subset_adjoin ⟨s.val, s.property, rfl⟩
  change g.range = P.candidate.toSubring
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using P.candidate.zero_mem
    | tmul s q =>
      let l : Stage := s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)
      let r : Stage := (1 : S₀) ⊗ₜ[R₀] q
      have hm : (s ⊗ₜ[R₀] q : Stage) = l * r := tensor_split (R := R₀) s q
      have hg : g (l * r) = g l * g r := g.map_mul' l r
      change g (s ⊗ₜ[R₀] q) ∈ P.candidate
      rw [hm, hg]
      exact P.candidate.mul_mem ((wideRamifiedStageMap_scalar P s).symm ▸ hS s)
        ((hQ q).symm ▸ P.candidate.algebraMap_mem (widePVBaseEquiv P.degree q))
    | add x y hx hy =>
      have hg : g (x + y) = g x + g y := g.map_add' x y
      change g (x + y) ∈ P.candidate
      rw [hg]
      exact P.candidate.add_mem hx hy
  · change P.candidate ≤ T
    rw [wideFrobeniusCandidate_eq_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(⟨s, hs⟩ : S₀) ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree),
      wideRamifiedStageMap_scalar P ⟨s, hs⟩⟩

/-- With its determined base map, the relative tensor stage is the actual
matrix candidate. -/
def wideRamifiedStageEquiv (P : RamifiedFundamental F Y) :
    RamifiedRelativeStage k₀ P.degree S₀ ≃+* P.candidate := by
  let f : RamifiedRelativeStage k₀ P.degree S₀ →+* P.candidate :=
    (wideRamifiedStageMap P).codRestrict P.candidate.toSubring fun x =>
    wideRamifiedStageMap_range P ▸ (show wideRamifiedStageMap P x ∈ (wideRamifiedStageMap P).range
      from ⟨x, rfl⟩)
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => wideRamifiedStageMap_injective P (congrArg Subtype.val h), fun y => by
      have hy : y.val ∈ (wideRamifiedStageMap P).range := (wideRamifiedStageMap_range P).symm ▸ y.property
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩
  exact { Equiv.ofBijective f hf with map_mul' := f.map_mul', map_add' := f.map_add' }

@[simp] theorem wideRamifiedStageEquiv_coe (P : RamifiedFundamental F Y)
    (x : RamifiedRelativeStage k₀ P.degree S₀) :
    (wideRamifiedStageEquiv P x).val = wideRamifiedStageMap P x := rfl

/-- An actual Laurent function in the ramified candidate already belongs to
the original prefactor algebra. -/
theorem mem_wideFrobeniusAlgebra_of_ramifiedTaylor_mem (P : RamifiedFundamental F Y)
    (f : WideE.WidePunctured) (hf : wideRamifiedTaylor P.degree P.positive f ∈ P.candidate) :
    f ∈ wideFrobeniusAlgebra F := by
  have hf' : wideRamifiedTaylor P.degree P.positive f ∈ (wideRamifiedStageMap P).range :=
    (wideRamifiedStageMap_range P).symm ▸ hf
  obtain ⟨t, ht⟩ := hf'
  obtain ⟨s, hs⟩ := ramifiedRelativeSeriesMap_exists_scalar_of_eq _ _ _ _ _ _ t
    (wideLaurentTaylor f) ht
  have he : (s : WideE.WidePunctured) = f := wideLaurentTaylor_injective hs
  exact he ▸ s.property

/-- The ordinary marked point ideal in the actual matrix candidate. -/
def widePVFiberIdeal (P : RamifiedFundamental F Y) : Ideal P.candidate :=
  (laurentLogBasePointIdeal k₀).map (algebraMap Q₀ P.candidate)

private theorem widePVFiberIdeal_map (P : RamifiedFundamental F Y) :
    widePVFiberIdeal P = (ramifiedOrdinaryFiberIdeal k₀ P.degree S₀).map
      (wideRamifiedStageEquiv P).toRingHom := by
  let e : RamifiedRelativeStage k₀ P.degree S₀ ≃+* P.candidate := wideRamifiedStageEquiv P
  let v := widePVBaseEquiv P.degree
  let i : RamifiedLogBase k₀ P.degree →ₐ[R₀] RamifiedRelativeStage k₀ P.degree S₀ :=
    Algebra.TensorProduct.includeRight
  have hi : e.toRingHom.comp i.toRingHom = (algebraMap Q₀ P.candidate).comp v.toRingHom := by
    apply RingHom.ext
    intro q
    apply Subtype.ext
    change (wideRamifiedStageEquiv P ((1 : S₀) ⊗ₜ[R₀] q)).val = algebraMap Q₀ L₀ (v q)
    exact (wideRamifiedStageEquiv_coe P _).trans (wideRamifiedStageMap_right P q)
  have hbase : laurentLogBasePointIdeal k₀ = (ramifiedLogPointIdeal k₀ P.degree).map v.toRingHom := by
    rw [laurentLogBasePointIdeal, ramifiedLogPointIdeal, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton, map_sub, map_one]
    change Ideal.span {Polynomial.C (LaurentPolynomial.T 1) - 1, Polynomial.X} =
      Ideal.span {v (Polynomial.C (WideE.KummerExtension.power k₀ P.degree 1)) - 1, v Polynomial.X}
    simp only [v, widePVBaseEquiv, Polynomial.coe_mapAlgEquiv, Polynomial.map_C, Polynomial.map_X]
    rfl
  change (laurentLogBasePointIdeal k₀).map _ = ((ramifiedLogPointIdeal k₀ P.degree).map i.toRingHom).map _
  rw [Ideal.map_map, hi, ← Ideal.map_map, ← hbase]

private def ramifiedOrdinaryFiberRingEquiv (k : Type*) [Field k] (q : ℕ)
    (S : Type*) [CommRing S] [Algebra (LaurentPolynomial k) S] :
    (RamifiedRelativeStage k q S ⧸ ramifiedOrdinaryFiberIdeal k q S) ≃+*
      (S ⧸ Ideal.span {algebraMap (LaurentPolynomial k) S (LaurentPolynomial.T 1) - 1}) :=
  (ramifiedOrdinaryFiberEquiv k q S).toRingEquiv

private theorem ramifiedOrdinaryFiberRingEquiv_class (k : Type*) [Field k] (q : ℕ)
    (S : Type*) [CommRing S] [Algebra (LaurentPolynomial k) S] (s : S) :
    ramifiedOrdinaryFiberRingEquiv k q S (Ideal.Quotient.mk _ (s ⊗ₜ[LaurentPolynomial k]
      (1 : RamifiedLogBase k q))) = Ideal.Quotient.mk _ s :=
  ramifiedOrdinaryFiberEquiv_class k q S s

/-- The ordinary PV fiber is the corresponding quotient of the actual
Laurent prefactor algebra. -/
def widePVFiberEquiv (P : RamifiedFundamental F Y) :
    (P.candidate ⧸ widePVFiberIdeal P) ≃+* (S₀ ⧸ wideStageFiberIdeal (wideFrobeniusAlgebra F)) := by
  have h : Ideal.span {algebraMap R₀ S₀ (LaurentPolynomial.T 1) - 1} =
      wideStageFiberIdeal (wideFrobeniusAlgebra F) := by
    rw [wideStageFiberIdeal, map_sub, map_one]
  exact ((Ideal.quotientEquiv _ _ (wideRamifiedStageEquiv P) (widePVFiberIdeal_map P)).symm.trans
    (ramifiedOrdinaryFiberRingEquiv k₀ P.degree S₀)).trans (Ideal.quotEquivOfEq h)

/-- The actual ordinary PV fiber embeds into the broad E-value ring. -/
def widePVFiberEmbedding (P : RamifiedFundamental F Y) :
    P.candidate ⧸ widePVFiberIdeal P →+* WideE.valueSubring :=
  (wideStageFiberEmbedding (wideFrobeniusAlgebra F) (wideFrobeniusAlgebra_stable F)).comp
    (widePVFiberEquiv P).toRingHom

theorem widePVFiberEmbedding_injective (P : RamifiedFundamental F Y) :
    Function.Injective (widePVFiberEmbedding P) :=
  (wideStageFiberEmbedding_injective _ (wideFrobeniusAlgebra_stable F)).comp (widePVFiberEquiv P).injective

/-- The class of an actual Laurent function in the PV fiber maps to its value
at one. -/
theorem widePVFiberEmbedding_prefactor (P : RamifiedFundamental F Y) (s : S₀) :
    widePVFiberEmbedding P (Ideal.Quotient.mk _ (wideRamifiedStageEquiv P
      (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)))) = wideStageEvaluation (wideFrobeniusAlgebra F) s := by
  have h : widePVFiberEquiv P (Ideal.Quotient.mk _ (wideRamifiedStageEquiv P
        (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)))) = Ideal.Quotient.mk _ s := by
    unfold widePVFiberEquiv
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotientEquiv_symm_mk,
      RingEquiv.symm_apply_apply, ramifiedOrdinaryFiberRingEquiv_class, Ideal.quotEquivOfEq_mk]
  change wideStageFiberEmbedding (wideFrobeniusAlgebra F) (wideFrobeniusAlgebra_stable F)
    (widePVFiberEquiv P _) = _
  rw [h]
  rfl

end

end EValuesFactorization
