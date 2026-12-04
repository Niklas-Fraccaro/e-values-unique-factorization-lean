import EValuesFactorization.ArithmeticInfinityTower
import EValuesFactorization.WidePVActualAdjointCover
import EValuesFactorization.WidePVCharacterKernelHopfTower

/-! The numerical character kernels and the arithmetic adjoint realizations
are available on one and the same tower of actual value stages. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 2300000 in
/-- The two inputs to the semisimple construction use the same original
Frobenius tower, rather than independently chosen cofinal sequences. -/
def HasActualValueCharacterAdjointTower (A : Subalgebra k₀ ℂ) (hB : exponentialAlgebra ≤ A) : Prop :=
  ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
    (P : ∀ n, RamifiedFundamental (F n) 0) (hV : Monotone fun n => wideFrobeniusAlgebra (F n)),
    (∀ n, HasFactorialAdjointCoverRealization F P hV n) ∧
      HasWidePVCharacterKernelHopfTower F P A hB hV

set_option maxHeartbeats 2600000 in
/-- The strict value ring has compatible numerical character kernels and
realized adjoint covers on its actual strict tower. -/
theorem exists_strictValueCharacterAdjointTower :
    HasActualValueCharacterAdjointTower strictNumericalValueAlgebra exponentialAlgebra_le_strictNumerical := by
  obtain ⟨_, F, P, _, hInf, hV, hD, hCover, hPhase, hFC, hCoverage⟩ :=
    exists_strictNumericalFrobeniusTower_with_infinity_and_coverage
  exact ⟨_, F, P, hV,
    exists_widePVActualAdjointCoverRealization F P (Or.inl rfl) hFC hV hCoverage hInf,
    exists_widePVCharacterKernelHopfTower F P strictNumericalValueAlgebra
      exponentialAlgebra_le_strictNumerical hV hD hCover hPhase⟩

set_option maxHeartbeats 2600000 in
/-- The broad value ring has compatible numerical character kernels and
realized adjoint covers on its actual broad tower. -/
theorem exists_wideValueCharacterAdjointTower :
    HasActualValueCharacterAdjointTower wideNumericalValueAlgebra exponentialAlgebra_le_wideNumerical := by
  obtain ⟨_, F, P, _, hInf, hV, hD, hCover, hPhase, hFC, hCoverage⟩ :=
    exists_wideNumericalFrobeniusTower_with_infinity_and_coverage
  exact ⟨_, F, P, hV,
    exists_widePVActualAdjointCoverRealization F P (Or.inr rfl) hFC hV hCoverage hInf,
    exists_widePVCharacterKernelHopfTower F P wideNumericalValueAlgebra
      exponentialAlgebra_le_wideNumerical hV hD hCover hPhase⟩

end

end EValuesFactorization
