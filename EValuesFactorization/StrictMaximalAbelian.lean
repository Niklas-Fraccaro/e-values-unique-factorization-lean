import EValuesFactorization.MaximalAbelianRadicalClosure
import EValuesFactorization.Units

/-! The maximal abelian group of the strict value fraction field. -/

namespace EValuesFactorization

noncomputable section

local notation "Eₛ" => StrictEUnit.strictEValueSubring

/-- The strict fraction field has the same abelian Galois group once its
fraction-unit quotient is given on a countably infinite free basis. -/
theorem strictMaximalAbelianContinuousEquiv
    (e : Nonempty (FractionUnitQuotient Eₛ (FractionRing Eₛ) ≃+ (ℕ →₀ ℤ))) :
    let F := FractionRing Eₛ
    let A := maximalAbelianSubfield F (AlgebraicClosure F)
    Nonempty ((A ≃ₐ[F] A) ≃ₜ* Multiplicative (ℕ → ProfiniteInteger)) := by
  obtain ⟨q⟩ := e
  exact subringComplex_fraction_maximalAbelianContinuousEquiv Eₛ exponentialAlgebra_le_strict
    WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp q

end

end EValuesFactorization
