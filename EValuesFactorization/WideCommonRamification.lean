import EValuesFactorization.WideStageDerivation
import EValuesFactorization.RamifiedStageDerivation

/-! The differential realization of actual Laurent stages at a common
ramification degree. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit LaurentPolynomial
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)

private theorem tensorFactorization {R A Q : Type*} [CommRing R] [CommRing A] [CommRing Q]
    [Algebra R A] [Algebra R Q] (a : A) (b : Q) :
    (a ⊗ₜ[R] b : A ⊗[R] Q) = (a ⊗ₜ[R] (1 : Q)) * ((1 : A) ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem tensorRealization_natural {R A B Q L : Type*}
    [CommRing R] [CommRing A] [CommRing B] [CommRing Q] [CommRing L]
    [Algebra R A] [Algebra R B] [Algebra R Q]
    (f : A →ₐ[R] B) (F : B ⊗[R] Q →+* L) (G : A ⊗[R] Q →+* L)
    (hleft : ∀ a, F (f a ⊗ₜ[R] (1 : Q)) = G (a ⊗ₜ[R] (1 : Q)))
    (hright : ∀ b, F ((1 : B) ⊗ₜ[R] b) = G ((1 : A) ⊗ₜ[R] b))
    (x : A ⊗[R] Q) :
    F (Algebra.TensorProduct.map f (AlgHom.id R Q) x) = G x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [tensorFactorization (R := R) (f a) b, tensorFactorization (R := R) a b,
      map_mul, map_mul, hleft, hright]

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 4096

attribute [local instance 2000] Subalgebra.toCommRing

local instance (priority := 3000) wideCommonPrefactorRing
    (S : Subalgebra R₀ WidePunctured) : CommRing S := S.toCommRing

local instance (priority := 3000) wideCommonPrefactorSemiring
    (S : Subalgebra R₀ WidePunctured) : Semiring S := (wideCommonPrefactorRing S).toSemiring

local instance (priority := 3000) wideCommonPrefactorAddGroup
    (S : Subalgebra R₀ WidePunctured) : AddCommGroup S :=
  (wideCommonPrefactorRing S).toAddCommGroup

local instance (priority := 3000) wideCommonPrefactorAddMonoid
    (S : Subalgebra R₀ WidePunctured) : AddCommMonoid S :=
  (wideCommonPrefactorRing S).toAddCommMonoid

local instance (priority := 3000) wideCommonPrefactorAddZero
    (S : Subalgebra R₀ WidePunctured) : AddZeroClass S :=
  (wideCommonPrefactorRing S).toAddZeroClass

local instance (priority := 3000) wideCommonPrefactorSelfModule
    (S : Subalgebra R₀ WidePunctured) : Module S S := Semiring.toModule

local instance (priority := 3000) wideCommonPrefactorAlgebra
    (S : Subalgebra R₀ WidePunctured) : Algebra R₀ S := S.algebra

local instance (priority := 3000) wideCommonPrefactorModule
    (S : Subalgebra R₀ WidePunctured) : Module R₀ S := S.algebra.toModule

local instance (priority := 3000) wideCommonPrefactorScalars
    (S : Subalgebra R₀ WidePunctured) : Algebra k₀ S := (S.restrictScalars k₀).algebra

local instance (priority := 3000) wideCommonPrefactorScalarModule
    (S : Subalgebra R₀ WidePunctured) : Module k₀ S := (wideCommonPrefactorScalars S).toModule

local instance (priority := 3200) wideCommonPrefactorScalarAction
    (S : Subalgebra R₀ WidePunctured) : SMul k₀ S := (wideCommonPrefactorScalars S).toSMul

local instance (priority := 3200) wideCommonPrefactorLaurentAction
    (S : Subalgebra R₀ WidePunctured) : SMul R₀ S := (wideCommonPrefactorAlgebra S).toSMul

local instance (priority := 3200) wideCommonPrefactorTower
    (S : Subalgebra R₀ WidePunctured) : IsScalarTower k₀ R₀ S :=
  IsScalarTower.of_algebraMap_eq (R := k₀) (S := R₀) (A := ↥S) fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply k₀ R₀ WidePunctured c)

local instance (priority := 3000) wideCommonPrefactorScalarCommutes
    (S : Subalgebra R₀ WidePunctured) : SMulCommClass R₀ k₀ S :=
  IsScalarTower.to_smulCommClass'

local instance wideCommonPrefactorNontrivial (S : Subalgebra R₀ WidePunctured) : Nontrivial S :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun x : S => (x : WidePunctured)) h)⟩⟩

local instance (priority := 3500) wideCommonTensorRing (S : Subalgebra R₀ WidePunctured)
    (q : ℕ) : CommRing (RamifiedRelativeStage k₀ q S) :=
  Algebra.TensorProduct.instCommRing (R := R₀) (A := ↥S) (B := RamifiedLogBase k₀ q)

local instance (priority := 4000) wideCommonTensorNonAssocSemiring
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    NonAssocSemiring (RamifiedRelativeStage k₀ q S) :=
  (wideCommonTensorRing S q).toNonAssocSemiring

local instance (priority := 4000) wideCommonTensorSemiring
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    Semiring (RamifiedRelativeStage k₀ q S) :=
  (wideCommonTensorRing S q).toSemiring

local instance (priority := 4000) wideCommonTensorRingStructure
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    Ring (RamifiedRelativeStage k₀ q S) :=
  (wideCommonTensorRing S q).toRing

local instance (priority := 4000) wideCommonTensorAddCommGroup
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    AddCommGroup (RamifiedRelativeStage k₀ q S) :=
  (wideCommonTensorRing S q).toAddCommGroup

local instance (priority := 3500) wideCommonTensorScalars
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    Algebra k₀ (RamifiedRelativeStage k₀ q S) :=
  Algebra.TensorProduct.leftAlgebra (R := R₀) (S := k₀) (A := ↥S) (B := RamifiedLogBase k₀ q)

local instance (priority := 3500) wideCommonTensorLaurentAlgebra
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) :
    Algebra R₀ (RamifiedRelativeStage k₀ q S) :=
  Algebra.TensorProduct.instAlgebra (R := R₀) (A := ↥S) (B := RamifiedLogBase k₀ q)

section Realization

variable (S : Subalgebra R₀ WidePunctured) (q : ℕ) (hq : 0 < q)

local notation "P" => RamifiedRelativeStage k₀ q S

private def wideCommonPrefactorTaylor : S →+* LaurentSeries k₀ :=
  wideLaurentTaylor.toRingHom.comp S.toSubring.subtype

private theorem wideCommonPrefactorTaylor_coordinate :
    wideCommonPrefactorTaylor S (algebraMap R₀ S (T 1)) = HahnSeries.single 1 1 :=
  wideLaurentTaylor_coordinate

private theorem wideCommonPrefactorTaylor_C (c : k₀) :
    wideCommonPrefactorTaylor S (algebraMap R₀ S (C c)) = HahnSeries.C c :=
  wideLaurentTaylor_C c

private def wideCommonRamificationMap : P →+* L₀ :=
  ramifiedRelativeSeriesMap k₀ q hq S (wideCommonPrefactorTaylor S)
    (wideCommonPrefactorTaylor_coordinate S)

private theorem wideCommonRamificationMap_left (s : S) :
    wideCommonRamificationMap S q hq (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ q)) =
      wideRamifiedTaylor q hq.ne' s.val := by
  have h := ramifiedRelativeSeriesMap_scalar k₀ q hq S (wideCommonPrefactorTaylor S)
    (wideCommonPrefactorTaylor_coordinate S) s
  rw [RatFunc.algebraMap_C] at h
  exact h

/-- The actual Laurent stage at degree q embeds by Taylor expansion and the
ramified Laurent–log substitution. -/
def wideCommonRamificationRealization : P →ₐ[k₀] L₀ :=
  { wideCommonRamificationMap S q hq with
    commutes' := fun c => by
      change wideCommonRamificationMap S q hq
        ((algebraMap k₀ S c) ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ q)) = algebraMap k₀ L₀ c
      rw [wideCommonRamificationMap_left]
      exact (wideRamifiedTaylor q hq.ne').commutes c }

theorem wideCommonRamificationRealization_injective :
    Function.Injective (wideCommonRamificationRealization S q hq) :=
  ramifiedRelativeSeriesMap_injective k₀ q hq S (wideCommonPrefactorTaylor S)
    (wideCommonPrefactorTaylor_coordinate S) (wideLaurentTaylor_injective.comp Subtype.val_injective)

@[simp] theorem wideCommonRamificationRealization_left (s : S) :
    wideCommonRamificationRealization S q hq (s ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ q)) =
      wideRamifiedTaylor q hq.ne' s.val :=
  wideCommonRamificationMap_left S q hq s

@[simp] theorem wideCommonRamificationRealization_right (a : RamifiedLogBase k₀ q) :
    wideCommonRamificationRealization S q hq ((1 : S) ⊗ₜ[R₀] a) =
      formalBaseEmbedding (a.map (KummerExtension.toLaurent k₀ q).toRingHom) :=
  ramifiedRelativeSeriesMap_right k₀ q hq S (wideCommonPrefactorTaylor S)
    (wideCommonPrefactorTaylor_coordinate S) (wideCommonPrefactorTaylor_C S) a

theorem wideCommonRamification_isDomain (hq : 0 < q) : IsDomain P :=
  Function.Injective.isDomain (wideCommonRamificationRealization S q hq).toRingHom
    (wideCommonRamificationRealization_injective S q hq)

variable (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)

/-- The canonical derivation extends Euler differentiation on the actual
prefactors and the ramified Laurent–log base. -/
def wideCommonRamificationDerivation :=
  ramifiedRelativeStageEulerDerivation k₀ (S := ↥S) hq (wideStageEulerDerivation S hS)
    (wideStageEulerDerivation_algebraMap S hS)

theorem wideCommonRamificationDerivation_right (a : RamifiedLogBase k₀ q) :
    wideCommonRamificationDerivation S q hq hS ((1 : S) ⊗ₜ[R₀] a) =
      (1 : S) ⊗ₜ[R₀] ramifiedLogEulerDerivation k₀ q a := by
  rw [wideCommonRamificationDerivation, ramifiedRelativeStageEulerDerivation_tmul k₀ hq,
    Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]

/-- The Taylor realization is a differential map for the actual Euler derivation. -/
theorem wideCommonRamificationRealization_differential (x : P) :
    formalAmbientDerivation q hq.ne' (wideCommonRamificationRealization S q hq x) =
      wideCommonRamificationRealization S q hq (wideCommonRamificationDerivation S q hq hS x) :=
  ramifiedRelativeSeriesMap_differential k₀ (S := ↥S) hq (wideStageEulerDerivation S hS)
    (wideStageEulerDerivation_algebraMap S hS) (wideCommonPrefactorTaylor S)
    (wideCommonPrefactorTaylor_coordinate S) (wideCommonPrefactorTaylor_C S)
    (fun s => wideRamifiedTaylor_euler q hq.ne' s.val) x

/-- The constants of the actual ramified Laurent stage are exactly the ground field. -/
theorem wideCommonRamification_constants (x : P)
    (hx : wideCommonRamificationDerivation S q hq hS x = 0) :
    ∃ c : k₀, algebraMap k₀ P c = x := by
  let F := wideCommonRamificationRealization S q hq
  have hz : formalAmbientDerivation q hq.ne' (F x) = 0 := by
    rw [show F x = wideCommonRamificationRealization S q hq x from rfl,
      wideCommonRamificationRealization_differential S q hq hS, hx, map_zero]
  obtain ⟨c, hc⟩ := (formalAmbientDerivation_constants q hq.ne' (F x)).mp hz
  exact ⟨c, (wideCommonRamificationRealization_injective S q hq)
    ((F.commutes c).trans hc)⟩

end Realization

section Inclusion

variable {S T' : Subalgebra R₀ WidePunctured} (h : S ≤ T') (q : ℕ)

/-- At a common ramification degree, an inclusion fixes the ramified base. -/
def wideCommonRamificationInclusion :
    RamifiedRelativeStage k₀ q S →ₐ[R₀] RamifiedRelativeStage k₀ q T' :=
  Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id R₀ (RamifiedLogBase k₀ q))

@[simp] theorem wideCommonRamificationInclusion_tmul (s : S) (a : RamifiedLogBase k₀ q) :
    wideCommonRamificationInclusion h q (s ⊗ₜ[R₀] a) =
      Subalgebra.inclusion h s ⊗ₜ[R₀] a := rfl

variable (hq : 0 < q)

/-- Both actual stages realize the same elements in the common ambient field. -/
theorem wideCommonRamificationInclusion_realization (x : RamifiedRelativeStage k₀ q S) :
    wideCommonRamificationRealization T' q hq (wideCommonRamificationInclusion h q x) =
      wideCommonRamificationRealization S q hq x := by
  exact tensorRealization_natural (R := R₀) (A := ↥S) (B := ↥T')
    (Q := RamifiedLogBase k₀ q) (Subalgebra.inclusion h)
    (wideCommonRamificationRealization T' q hq).toRingHom
    (wideCommonRamificationRealization S q hq).toRingHom
    (fun a => (wideCommonRamificationRealization_left T' q hq (Subalgebra.inclusion h a)).trans
      (wideCommonRamificationRealization_left S q hq a).symm)
    (fun b => (wideCommonRamificationRealization_right T' q hq b).trans
      (wideCommonRamificationRealization_right S q hq b).symm) x

theorem wideCommonRamificationInclusion_injective (hq : 0 < q) :
    Function.Injective (wideCommonRamificationInclusion h q) := by
  intro x y hxy
  apply wideCommonRamificationRealization_injective S q hq
  rw [← wideCommonRamificationInclusion_realization h q hq x,
    ← wideCommonRamificationInclusion_realization h q hq y, hxy]

variable (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)
  (hT : ∀ x ∈ T', widePuncturedDerivation x ∈ T')

/-- The inclusion of actual stages at the same ramification degree commutes with Euler differentiation. -/
theorem wideCommonRamificationInclusion_differential (x : RamifiedRelativeStage k₀ q S) :
    wideCommonRamificationDerivation T' q hq hT (wideCommonRamificationInclusion h q x) =
      wideCommonRamificationInclusion h q (wideCommonRamificationDerivation S q hq hS x) :=
  mixedRelativeTensorDerivation_map WideE.laurentEulerDerivation
    (wideStageEulerDerivation S hS) (ramifiedLogEulerDerivation k₀ q)
    (wideStageEulerDerivation T' hT) (ramifiedLogEulerDerivation k₀ q)
    (wideStageEulerDerivation_algebraMap S hS) (ramifiedLogEulerDerivation_algebraMap k₀ hq)
    (wideStageEulerDerivation_algebraMap T' hT) (ramifiedLogEulerDerivation_algebraMap k₀ hq)
    (Subalgebra.inclusion h) (AlgHom.id R₀ (RamifiedLogBase k₀ q))
    (wideStageEulerDerivation_inclusion h hS hT) (fun _ => rfl) x

end Inclusion

end

end EValuesFactorization
