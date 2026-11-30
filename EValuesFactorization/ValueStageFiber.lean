import EValuesFactorization.ValueEvaluation

/-! Numerical evaluation on differentially stable subalgebras of the wide
Laurent algebra gives injective stage fibers and compatible inclusions. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped WideE

local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex
local notation "π₀" => (T 1 - 1 : R₀)

local instance wideStageFiberRing (S : Subalgebra R₀ WidePunctured) : CommRing S := S.toCommRing

set_option synthInstance.maxHeartbeats 120000 in
/-- A generated Laurent algebra is differential once derivatives of its
generators lie in the algebra. -/
theorem widePunctured_adjoin_stable (s : Set WidePunctured)
    (h : ∀ x ∈ s, widePuncturedDerivation x ∈ Algebra.adjoin R₀ s) :
    ∀ x ∈ Algebra.adjoin R₀ s, widePuncturedDerivation x ∈ Algebra.adjoin R₀ s := by
  let S := Algebra.adjoin R₀ s
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    change widePuncturedDerivation (puncturedLaurentEmbedding r) ∈ S
    rw [puncturedLaurentEmbedding_derivation]
    exact S.algebraMap_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact S.add_mem hx hy
  | mul x y hx hy hdx hdy =>
    rw [widePuncturedDerivation_mul]
    exact S.add_mem (S.mul_mem hdx hy) (S.mul_mem hx hdy)

/-- Numerical evaluation on a subalgebra containing the Laurent scalars. -/
def wideStageEvaluation (S : Subalgebra R₀ WidePunctured) : S →+* WideE.valueSubring :=
  wideLaurentEvaluation.comp S.val.toRingHom

/-- The fiber ideal at one inside a stage. -/
def wideStageFiberIdeal (S : Subalgebra R₀ WidePunctured) : Ideal S :=
  Ideal.span {algebraMap R₀ S π₀}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- The division at one preserves a differential stage, so its numerical fiber
has the same kernel as the quotient by the coordinate minus one. -/
theorem ker_wideStageEvaluation (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    RingHom.ker (wideStageEvaluation S) = wideStageFiberIdeal S := by
  ext u
  rw [RingHom.mem_ker, wideStageFiberIdeal, Ideal.mem_span_singleton]
  constructor
  · intro hu
    have h0 : puncturedEvaluation 1 (u : WidePunctured) = 0 :=
      congrArg (fun x : WideE.valueSubring => (x : ℂ)) hu
    let M := S.toSubmodule
    let x : M := ⟨u, u.property⟩
    obtain ⟨v, hv⟩ := exists_smul_coordinate_sub_one_of_wideEvaluation_eq_zero M hS x h0
    let y : S := ⟨v, v.property⟩
    have hy : π₀ • (y : WidePunctured) = (u : WidePunctured) :=
      congrArg (fun z : M => (z : WidePunctured)) hv
    have hmul : (algebraMap R₀ S π₀) * y = u := by
      rw [← Algebra.smul_def]
      exact Subtype.ext hy
    exact ⟨y, hmul.symm⟩
  · rintro ⟨v, rfl⟩
    have hπ : (wideStageEvaluation S) (algebraMap R₀ S π₀) = 0 := by
      apply RingHom.mem_ker.mp
      change puncturedLaurentEmbedding π₀ ∈ RingHom.ker wideLaurentEvaluation
      rw [ker_wideLaurentEvaluation]
      exact Ideal.mem_span_singleton_self _
    rw [map_mul, hπ, zero_mul]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
/-- The stage fiber is the actual subring of numerical values of the stage. -/
def wideStageFiberEquiv (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    (S ⧸ wideStageFiberIdeal S) ≃+* (wideStageEvaluation S).range :=
  (Ideal.quotEquivOfEq (ker_wideStageEvaluation S hS).symm).trans
    (RingHom.quotientKerEquivRange (wideStageEvaluation S))

/-- The canonical embedding of a differential stage fiber into the full value ring. -/
def wideStageFiberEmbedding (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    S ⧸ wideStageFiberIdeal S →+* WideE.valueSubring :=
  (wideStageEvaluation S).range.subtype.comp (wideStageFiberEquiv S hS).toRingHom

set_option synthInstance.maxHeartbeats 120000 in
theorem wideStageFiberEmbedding_injective (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    Function.Injective (wideStageFiberEmbedding S hS) := by
  intro x y h
  apply (wideStageFiberEquiv S hS).injective
  exact Subtype.ext h

/-- A stage inclusion induces the corresponding map of evaluation fibers. -/
def wideStageFiberMap {S T : Subalgebra R₀ WidePunctured} (h : S ≤ T) :
    (S ⧸ wideStageFiberIdeal S) →+* (T ⧸ wideStageFiberIdeal T) :=
  Ideal.quotientMap (wideStageFiberIdeal T) (Subalgebra.inclusion h).toRingHom (by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change (Subalgebra.inclusion h) (algebraMap R₀ S π₀) ∈ wideStageFiberIdeal T
    rw [AlgHom.commutes]
    exact Ideal.mem_span_singleton_self _)

/-- Fiber inclusions commute with the numerical realization in the same value ring. -/
theorem wideStageFiberEmbedding_comp {S T : Subalgebra R₀ WidePunctured} (h : S ≤ T)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)
    (hT : ∀ x ∈ T, widePuncturedDerivation x ∈ T) :
    (wideStageFiberEmbedding T hT).comp (wideStageFiberMap h) = wideStageFiberEmbedding S hS := by
  apply RingHom.ext
  intro u
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := wideStageFiberIdeal S) u
  rfl

end

end EValuesFactorization
