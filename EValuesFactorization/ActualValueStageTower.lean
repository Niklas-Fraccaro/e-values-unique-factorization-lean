import EValuesFactorization.ActualValueRingStructure
import EValuesFactorization.ActualValueStages

/-! The finite stage tower for the concrete strict and broad value rings. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance valueStageTowerCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1700000

private theorem ValueStageChart.countableVariables {k B A C J : Type} [Field k]
    [CommRing B] [Nontrivial B] [CommRing A] [CommRing C] [Algebra k B] [Algebra k A] [Algebra k C]
    [Countable A] (e : ValueStageChart k B A C J) (augmentation : C →ₐ[k] k) : Countable J := by
  let j₁ : MvPolynomial J k →ₐ[k] MvPolynomial J k ⊗[k] C := Algebra.TensorProduct.includeLeft
  let j₂ : (MvPolynomial J k ⊗[k] C) →ₐ[k] (B ⊗[k] (MvPolynomial J k ⊗[k] C)) :=
    Algebra.TensorProduct.includeRight
  have h₁ : Injective j₁ := Algebra.TensorProduct.includeLeft_injective
    ((show LeftInverse augmentation (algebraMap k C) from augmentation.commutes).injective)
  have h₂ : Injective j₂ := Algebra.TensorProduct.includeRight_injective (algebraMap k B).injective
  exact (e.injective.comp (h₂.comp (h₁.comp MvPolynomial.X_injective))).countable

/-- A chosen structure chart and its embedded finite stages, with the given inclusion
of the exponential coefficient algebra. -/
def HasActualValueStageTower (A : Subalgebra k₀ ℂ) (hB : B₀ ≤ A) : Prop :=
  letI : Algebra B₀ A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ B₀ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ∃ (S : Subalgebra B₀ A) (solvable : Prop) (V : ValueRingStructure k₀ A S solvable),
    letI := V.semisimpleRing
    letI := V.semisimpleAlgebra
    Nonempty (FiniteValueStageTower (V.chart.restrictScalars k₀) V.factors.factor)

theorem HasActualValueRingStructure.valueStageTower {A : Subalgebra k₀ ℂ} {hB : B₀ ≤ A} [Countable A]
    (h : HasActualValueRingStructure A hB) : HasActualValueStageTower A hB := by
  letI : Algebra B₀ A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ B₀ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hChart⟩ := h
  obtain ⟨V⟩ := hChart 0
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  letI := ValueStageChart.countableVariables (k := k₀) (B := B₀) (A := A) (C := V.semisimple)
    (J := Fin V.initialDimension ⊕ V.furtherVariables)
    (V.chart.restrictScalars k₀) V.semisimpleAugmentation
  letI := V.factors.countableIndex
  exact ⟨_, _, V, FiniteValueStageTower.exists_of_countable V.factors.tensor⟩

/-- The strict E-value ring has a single exhaustive tower of its finite coordinate stages. -/
theorem strict_valueStageTower :
    HasActualValueStageTower strictNumericalValueAlgebra exponentialAlgebra_le_strictNumerical := by
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  exact strict_valueRingStructure.valueStageTower

/-- The broad E-value ring has a single exhaustive tower of its finite coordinate stages. -/
theorem wide_valueStageTower :
    HasActualValueStageTower wideNumericalValueAlgebra exponentialAlgebra_le_wideNumerical := by
  letI : Countable wideNumericalValueAlgebra := wideValueSubring_countable
  exact wide_valueRingStructure.valueStageTower

end

end EValuesFactorization
