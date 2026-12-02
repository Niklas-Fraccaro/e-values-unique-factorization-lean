import EValuesFactorization.WidePVPhaseCoverage
import EValuesFactorization.CharacterCoefficientAlgebra

/-! The numerical characters of cofinal actual PV stages generate the exponential algebra. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q₀" => LaurentLogBase kL

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)
  (p : ∀ n, (P n).candidate →ₐ[kL] kL)
  (hp : ∀ n, (p n).comp (IsScalarTower.toAlgHom kL Q₀ (P n).candidate) = laurentLogBasePoint kL)

local instance phaseTowerGroupRing (n : ℕ) : CommRing (widePVGroup (P n)) :=
  widePVGroupCoordinateRing (P n)

local notation "V" => (fun n => wideFrobeniusAlgebra (F n))
local notation "j" => (fun n => widePVGroupNumerical (P n) (widePVMarkedChart (P n) (p n) (hp n)))

/-- In any actual tower containing both signs of each phase, the numerical character
algebra is exactly the exponential coefficient algebra. -/
theorem widePVCharacterAlgebra_eq_exponentialAlgebra
    (hcover : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ V n ∧ wideLaurentExponential (-b) ∈ V n) :
    letI : ∀ n, Bialgebra k₀ (widePVGroup (P n)) := fun n => (widePVGroupHopf (P n)).toBialgebra
    Algebra.adjoin k₀ (numericalGrouplikeValues j) = exponentialAlgebra := by
  letI : ∀ n, Bialgebra k₀ (widePVGroup (P n)) := fun n => (widePVGroupHopf (P n)).toBialgebra
  apply adjoin_numericalGrouplikeValues_eq_exponentialAlgebra j
    (fun n => widePVGroupNumerical_unit (P n) (widePVMarkedChart (P n) (p n) (hp n)))
  intro b
  obtain ⟨n, hpos, hneg⟩ := hcover b
  obtain ⟨χ, c, hc, he⟩ := exists_widePVNormalizedGrouplike_with_phase (P n) b hpos hneg (p n) (hp n)
  exact ⟨c, hc, n, χ, he⟩

theorem widePVCharacterAlgebra_eq_exponentialAlgebra_of_wide_cover
    (hmono : Monotone V) (hcover : ∀ f : WidePunctured, ∃ n, f ∈ V n) :
    letI : ∀ n, Bialgebra k₀ (widePVGroup (P n)) := fun n => (widePVGroupHopf (P n)).toBialgebra
    Algebra.adjoin k₀ (numericalGrouplikeValues j) = exponentialAlgebra := by
  apply widePVCharacterAlgebra_eq_exponentialAlgebra F P p hp
  intro b
  obtain ⟨m, hm⟩ := hcover (wideLaurentExponential b)
  obtain ⟨n, hn⟩ := hcover (wideLaurentExponential (-b))
  exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

theorem widePVCharacterAlgebra_eq_exponentialAlgebra_of_strict_cover
    (hmono : Monotone V) (hcover : ∀ f : strictInWideLaurent, ∃ n, f.val ∈ V n) :
    letI : ∀ n, Bialgebra k₀ (widePVGroup (P n)) := fun n => (widePVGroupHopf (P n)).toBialgebra
    Algebra.adjoin k₀ (numericalGrouplikeValues j) = exponentialAlgebra := by
  apply widePVCharacterAlgebra_eq_exponentialAlgebra F P p hp
  intro b
  let f : strictInWideLaurent := ⟨wideLaurentExponential b, wideLaurentExponential_hasStrictNumerator b⟩
  let g : strictInWideLaurent := ⟨wideLaurentExponential (-b), wideLaurentExponential_hasStrictNumerator (-b)⟩
  obtain ⟨m, hm⟩ := hcover f
  obtain ⟨n, hn⟩ := hcover g
  exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

end

end EValuesFactorization
