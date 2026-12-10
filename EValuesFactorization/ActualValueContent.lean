import EValuesFactorization.ValueFractionScalars
import EValuesFactorization.WidePVCharacterTensor

/-! Proposition 11 on the strict and broad rings and their original scalar embeddings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra
local notation "Eₛ" => StrictEUnit.strictEValueSubring
local notation "E𝓌" => WideE.valueSubring

local instance valueContentCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 150000

/-- Multiplicative scalar content on the strict E-value ring. -/
def strictValueContent : Content exponentialToStrict := Classical.choice (by
  letI : Algebra B₀ Eₛ := exponentialToStrict.toAlgebra
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_strictValueCharacterTensor
  letI := ring
  letI := coeff
  letI := isDomain_of_tensorDecomposition_right e
  exact ⟨content_of_tensorDecomposition e exponentialTensorContent_of_isDomain⟩)

/-- Multiplicative scalar content on the broad E-value ring. -/
def wideValueContent : Content exponentialToWide := Classical.choice (by
  letI : Algebra B₀ E𝓌 := exponentialToWide.toAlgebra
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_wideValueCharacterTensor
  letI := ring
  letI := coeff
  letI := isDomain_of_tensorDecomposition_right e
  exact ⟨content_of_tensorDecomposition e exponentialTensorContent_of_isDomain⟩)

/-- The strict E-value ring meets the scalar field in the exponential algebra. -/
theorem strictValueScalarIntersection :
    (algebraMap Eₛ (FractionRing Eₛ)).range ⊓
      (valueFractionScalarMap exponentialToStrict_injective).range =
        ((algebraMap Eₛ (FractionRing Eₛ)).comp exponentialToStrict).range := by
  letI : Algebra B₀ Eₛ := exponentialToStrict.toAlgebra
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_strictValueCharacterTensor
  letI := ring
  letI := coeff
  letI := isDomain_of_tensorDecomposition_right e
  exact fractionValueScalarIntersection exponentialToStrict_injective
    (scalarIntersection_of_tensorDecomposition e)

/-- The broad E-value ring meets the scalar field in the exponential algebra. -/
theorem wideValueScalarIntersection :
    (algebraMap E𝓌 (FractionRing E𝓌)).range ⊓
      (valueFractionScalarMap exponentialToWide_injective).range =
        ((algebraMap E𝓌 (FractionRing E𝓌)).comp exponentialToWide).range := by
  letI : Algebra B₀ E𝓌 := exponentialToWide.toAlgebra
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_wideValueCharacterTensor
  letI := ring
  letI := coeff
  letI := isDomain_of_tensorDecomposition_right e
  exact fractionValueScalarIntersection exponentialToWide_injective
    (scalarIntersection_of_tensorDecomposition e)

end

end EValuesFactorization
