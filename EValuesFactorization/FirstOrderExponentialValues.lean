import EValuesFactorization.FirstOrderCharacter
import EValuesFactorization.CharacterPhases
import EValuesFactorization.ExponentialLaurentStage

/-! First-order characters realize the exponential phases in marked PV fibers. -/

noncomputable section

open WideE LaurentPolynomial
open scoped TensorProduct WideE

namespace EValuesFactorization

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Γ[" A "]" => normalizedGrouplikeUnits (k := k₀) (H := A)

section Point

variable {B S H : Type*} [CommRing B] [CommRing S] [CommRing H] [Nontrivial S]
  [Algebra k₀ B] [Algebra k₀ S] [Algebra B S] [IsScalarTower k₀ B S] [HopfAlgebra k₀ H]
  (X : WideE.AffineHopfTorsor k₀ B S H) (d : Derivation k₀ S S)
  (hX : ∀ s, StrictEUnit.tensorDerivation d (X.coaction s) = X.coaction (d s))
  (hC : ∀ s, d s = 0 → ∃ c : k₀, algebraMap k₀ S c = s)
  (u : Sˣ) (a : B) (hu : d (u : S) = algebraMap B S a * (u : S))

/-- The first-order character, viewed as a member of the normalized grouplike group. -/
def firstOrderNormalizedGrouplike : Γ[H] :=
  ⟨firstOrderCharacter X d hX hC u a hu,
    (mem_normalizedGrouplikeUnits (k := k₀) _).mpr
      ⟨firstOrderCharacter_comul X d hX hC u a hu,
       firstOrderCharacter_counit X d hX hC u a hu⟩⟩

local notation "g" => firstOrderNormalizedGrouplike X d hX hC u a hu

variable (p : S →ₐ[k₀] k₀) (j : H →ₐ[k₀] ℂ)

/-- Numerical evaluation of the character divides the marked fiber value by the algebraic
point value of the original unit. -/
theorem firstOrderNormalizedGrouplike_numerical :
    j ((g).val : H) =
      (↑((p (u : S))⁻¹) : ℂ) * j (StrictEUnit.pointTensorEval p H (X.coaction (u : S))) := by
  simpa only [map_mul, j.commutes] using
    congrArg (fun x : H => j x) (firstOrderCharacter_point X d hX hC u a hu p)

include hX hC hu in
/-- An exponential value in the marked fiber gives a nonzero scalar exponential value
of a normalized grouplike unit. -/
theorem exists_normalizedGrouplike_of_firstOrder_exponential_value (b : k₀)
    (hb : j (StrictEUnit.pointTensorEval p H (X.coaction (u : S))) = Complex.exp (b : ℂ)) :
    ∃ (χ : Γ[H]) (c : k₀), c ≠ 0 ∧ j (χ.val : H) = (c : ℂ) * Complex.exp (b : ℂ) := by
  refine ⟨g, (p (u : S))⁻¹, inv_ne_zero (u.isUnit.map p).ne_zero, ?_⟩
  rw [firstOrderNormalizedGrouplike_numerical X d hX hC u a hu p j, hb]

/-- With the numerical unit classification, the normalized grouplike has the given phase. -/
theorem firstOrderNormalizedGrouplike_phase
    (classify : ∀ v : Hˣ, WideE.IsAlgebraicScalarExp (j (v : H))) (b : k₀)
    (hb : j (StrictEUnit.pointTensorEval p H (X.coaction (u : S))) = Complex.exp (b : ℂ)) :
    normalizedGrouplikePhase j classify (Additive.ofMul g) = b := by
  change exponentialPhaseOfUnit j classify (g).val = b
  apply exponentialPhaseOfUnit_eq j classify (g).val (inv_ne_zero (u.isUnit.map p).ne_zero)
  rw [firstOrderNormalizedGrouplike_numerical X d hX hC u a hu p j, hb]

end Point

section LaurentStage

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

local instance firstOrderLaurentStageRing (A : Subalgebra R₀ WidePunctured) :
    CommRing A := A.toCommRing

local instance firstOrderLaurentStageAlgebra (A : Subalgebra R₀ WidePunctured) :
    Algebra k₀ A := A.algebra'

local instance firstOrderLaurentStageBaseAlgebra (A : Subalgebra R₀ WidePunctured) :
    Algebra R₀ A := A.algebra

variable (A : Subalgebra R₀ WidePunctured) (b : k₀)
  (hpos : wideLaurentExponential b ∈ A) (hneg : wideLaurentExponential (-b) ∈ A)

/-- A Laurent stage containing both exponential phases contains the corresponding unit. -/
def wideLaurentExponentialUnit : Aˣ where
  val := ⟨wideLaurentExponential b, hpos⟩
  inv := ⟨wideLaurentExponential (-b), hneg⟩
  val_inv := Subtype.ext (show wideLaurentExponential b * wideLaurentExponential (-b) = 1 by
    rw [← wideLaurentExponential_add, add_neg_cancel, wideLaurentExponential_zero])
  inv_val := Subtype.ext (show wideLaurentExponential (-b) * wideLaurentExponential b = 1 by
    rw [← wideLaurentExponential_add, neg_add_cancel, wideLaurentExponential_zero])

local notation "u" => wideLaurentExponentialUnit A b hpos hneg

@[simp] theorem wideLaurentExponentialUnit_coe :
    ((u : A) : WidePunctured) = wideLaurentExponential b := rfl

@[simp] theorem wideLaurentExponentialUnit_evaluate :
    puncturedEvaluation 1 ((u : A) : WidePunctured) = Complex.exp (b : ℂ) :=
  puncturedEvaluation_exponential_at_one b

/-- The actual exponential unit satisfies the first-order Euler equation in a compatible
Laurent stage. -/
theorem wideLaurentExponentialUnit_euler (d : Derivation k₀ A A)
    (hd : ∀ x : A, (d x : WidePunctured) = wideEulerDerivation (x : WidePunctured)) :
    d (u : A) = algebraMap R₀ A (C b * T 1) * (u : A) := by
  apply Subtype.ext
  change (d (u : A) : WidePunctured) =
    puncturedLaurentEmbedding (C b * T 1) * wideLaurentExponential b
  rw [hd]
  exact wideLaurentExponential_euler b

end LaurentStage

end EValuesFactorization
