import EValuesFactorization.WideLaurentDerivation
import EValuesFactorization.ValueStageFiber

/-! The Euler connection on the actual Laurent stage and its naturality under
inclusion. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1600000

local instance wideStageEulerRing (S : Subalgebra R₀ WidePunctured) : CommRing S := S.toCommRing
local instance wideStageEulerScalar (S : Subalgebra R₀ WidePunctured) : Algebra k₀ S :=
  (S.restrictScalars k₀).algebra

/-- The Euler derivation restricted to a differential Laurent stage. -/
def wideStageEulerDerivation (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) : Derivation k₀ S S :=
  Derivation.mk'
    { toFun := fun x => ⟨wideEulerDerivation x.val, by
        rw [wideEulerDerivation_apply, ← puncturedLaurentEmbedding_coordinate]
        exact S.mul_mem (S.algebraMap_mem (T 1)) (hS _ x.property)⟩
      map_add' := fun x y => Subtype.ext (map_add wideEulerDerivation x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul wideEulerDerivation.toLinearMap a x.val) }
    (fun x y => Subtype.ext (wideEulerDerivation.leibniz x.val y.val))

@[simp] theorem wideStageEulerDerivation_coe (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) (x : S) :
    (wideStageEulerDerivation S hS x : WidePunctured) = wideEulerDerivation x.val := rfl

theorem wideStageEulerDerivation_algebraMap (S : Subalgebra R₀ WidePunctured)
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) (a : R₀) :
    wideStageEulerDerivation S hS (algebraMap R₀ S a) =
      algebraMap R₀ S (laurentEulerDerivation a) := by
  apply Subtype.ext
  change wideEulerDerivation (puncturedLaurentEmbedding a) =
    puncturedLaurentEmbedding (laurentEulerDerivation a)
  rw [wideEulerDerivation_apply, puncturedLaurentEmbedding_derivation,
    ← puncturedLaurentEmbedding_coordinate, ← map_mul]
  change puncturedLaurentEmbedding (T 1 * (T (-1) * laurentEulerDerivation a)) = _
  have hT : (T 1 : R₀) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  rw [← mul_assoc, hT, one_mul]

theorem wideStageEulerDerivation_inclusion {S T' : Subalgebra R₀ WidePunctured} (h : S ≤ T')
    (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S) (hT : ∀ x ∈ T', widePuncturedDerivation x ∈ T')
    (x : S) :
    wideStageEulerDerivation T' hT (Subalgebra.inclusion h x) =
      Subalgebra.inclusion h (wideStageEulerDerivation S hS x) :=
  Subtype.ext rfl

end

end EValuesFactorization
