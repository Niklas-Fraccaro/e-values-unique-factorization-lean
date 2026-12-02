import EValuesFactorization.ValueStageFiber
import EValuesFactorization.WideStageValues

/-! Ordinary evaluation of a Laurent stage as a map to its numerical image. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀

set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable (S : Subalgebra R₀ WidePunctured)

local instance specializationRing : CommRing S := S.toCommRing
local instance specializationGround : Algebra k₀ S := (S.restrictScalars k₀).algebra

/-- Ordinary evaluation with codomain its actual embedded numerical algebra. -/
def wideStageSpecialization : S →ₐ[k₀] wideStageValues S :=
  ((puncturedEvaluation 1).comp (S.restrictScalars k₀).val).codRestrict (wideStageValues S)
    (fun s => ⟨s.val, s.property, rfl⟩)

theorem wideStageSpecialization_apply (s : S) :
    wideStageSpecialization S s = ⟨wideStageEvaluation S s, ⟨s.val, s.property, rfl⟩⟩ := rfl

theorem wideStageSpecialization_surjective : Function.Surjective (wideStageSpecialization S) := by
  rintro ⟨a, s, hs, rfl⟩
  exact ⟨⟨s, hs⟩, rfl⟩

theorem wideStageSpecialization_ker (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    RingHom.ker (wideStageSpecialization S).toRingHom = wideStageFiberIdeal S := by
  rw [← ker_wideStageEvaluation S hS]
  ext s
  change wideStageSpecialization S s = 0 ↔ wideStageEvaluation S s = 0
  constructor
  · intro h
    exact Subtype.ext (congrArg (fun y : wideStageValues S => (y : ℂ)) h)
  · intro h
    exact Subtype.ext (congrArg (fun y : WideE.valueSubring => (y : ℂ)) h)

/-- Quotienting by the ordinary fiber ideal identifies a differential Laurent
stage with its numerical values. -/
def wideStageSpecializationEquiv (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) :
    (S ⧸ wideStageFiberIdeal S) ≃ₐ[k₀] wideStageValues S :=
  (Ideal.quotientEquivAlgOfEq k₀ (wideStageSpecialization_ker S hS).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (wideStageSpecialization_surjective S))

theorem wideStageSpecializationEquiv_mk (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) (s : S) :
    wideStageSpecializationEquiv S hS (Ideal.Quotient.mk _ s) = wideStageSpecialization S s :=
  rfl

end

end EValuesFactorization
