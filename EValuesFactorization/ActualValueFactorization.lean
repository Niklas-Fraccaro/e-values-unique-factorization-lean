import EValuesFactorization.ArithmeticInfinityTower
import EValuesFactorization.WidePVActualAdjointCover
import EValuesFactorization.ValueFactorizationFromLocalization

/-! The two parts of the factorization theorem for the actual value rings. -/

namespace EValuesFactorization

noncomputable section

local notation "Eₛ" => StrictEUnit.strictEValueSubring
local notation "E𝓌" => WideE.valueSubring

set_option maxHeartbeats 2500000 in
/-- The strict scalar localization is factorial. -/
theorem strictLocalizedValues_factorial : UniqueFactorizationMonoid StrictLocalizedValues := by
  obtain ⟨ds, F, P, _, hInf, hV, hD, hCover, hPhase, hFC, hCoverage⟩ :=
    exists_strictNumericalFrobeniusTower_with_infinity_and_coverage
  have hCovers := exists_widePVActualAdjointCoverRealization F P (Or.inl rfl) hFC hV hCoverage hInf
  exact scalarLocalization_factorial_of_widePVAdjointCoverRealizations F P
    strictNumericalValueAlgebra exponentialAlgebra_le_strictNumerical hV hD hCover hPhase
    strict_unit_mem_scalarImage hCovers

set_option maxHeartbeats 2500000 in
/-- The broad scalar localization is factorial. -/
theorem wideLocalizedValues_factorial : UniqueFactorizationMonoid WideLocalizedValues := by
  obtain ⟨ds, F, P, _, hInf, hV, hD, hCover, hPhase, hFC, hCoverage⟩ :=
    exists_wideNumericalFrobeniusTower_with_infinity_and_coverage
  have hCovers := exists_widePVActualAdjointCoverRealization F P (Or.inr rfl) hFC hV hCoverage hInf
  exact scalarLocalization_factorial_of_widePVAdjointCoverRealizations F P
    wideNumericalValueAlgebra exponentialAlgebra_le_wideNumerical hV hD hCover hPhase
    wide_unit_mem_scalarImage hCovers

/-- Every strict value has its unique mixed factorization, and its
irreducibles are prime. -/
theorem strict_factorization :
    (∀ x : FactorClasses Eₛ, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToStrict SimpleClassOnLine) x s) ∧
    (∀ x : Eₛ, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid Eₛ := by
  letI : UniqueFactorizationMonoid StrictLocalizedValues := strictLocalizedValues_factorial
  exact strict_factorization_of_factorialLocalization

/-- Every broad value has its unique mixed factorization, and its
irreducibles are prime. -/
theorem wide_factorization :
    (∀ x : FactorClasses E𝓌, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToWide SimpleClassOnLine) x s) ∧
    (∀ x : E𝓌, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid E𝓌 := by
  letI : UniqueFactorizationMonoid WideLocalizedValues := wideLocalizedValues_factorial
  exact wide_factorization_of_factorialLocalization

end

end EValuesFactorization
