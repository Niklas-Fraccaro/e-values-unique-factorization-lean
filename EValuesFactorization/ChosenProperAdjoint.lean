import EValuesFactorization.ActualAbsoluteReductiveAdjointQuotient
import EValuesFactorization.AbsolutePolynomialDeckFiniteType
import EValuesFactorization.ReductiveQuotientCenterDetection

/-! Choose the marked proper absolute quotient and retain the derived
adjoint data required by the finite factorial construction. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Polynomial

variable {k G H σ C : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype σ] [DecidableEq σ] [Group C] [Fintype C] [DecidableEq C]

local instance chosenProperRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance chosenProperAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup

private def ChosenProperAdjointData
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k)) : Prop :=
  ∃ Q : UnitriangularKernelQuotient k H, Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
    AbsoluteReductiveAdjointQuotientData e chart φ F Q

private def ChosenProperAdjointDataWithLiteralAdjoint
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k)) : Prop :=
  ∃ Q : UnitriangularKernelQuotient k H, Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter ∧
    AbsoluteReductiveAdjointQuotientDataWithLiteralAdjoint e chart φ F Q

set_option maxHeartbeats 1300000 in
/-- The proper quotient of a marked absolute group is constructed from one
actual reductive quotient and its literal derived adjoint coordinate algebra. -/
theorem exists_chosenProperAdjoint_withLiteralAdjoint
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ =
      (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom) :
    ChosenProperAdjointDataWithLiteralAdjoint e chart φ F := by
  obtain ⟨Q, hQ, hDetect⟩ := UnitriangularKernelQuotient.exists_reductiveMatrixData_detects_center
    (k := k) (H := H)
  letI : Algebra.FiniteType k G := finiteType_of_absolutePolynomialDeckChart chart
  obtain ⟨_, U, hU⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := G)
  exact ⟨Q, hQ, hDetect, exists_actualAbsoluteReductiveAdjointQuotient_withLiteralAdjoint Q hQ e chart φ F hF U hU⟩

/-- The chosen quotient with its original marked deck interface. -/
theorem exists_chosenProperAdjoint
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ =
      (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom) :
    ChosenProperAdjointData e chart φ F := by
  obtain ⟨Q, hQ, hDetect, h⟩ := exists_chosenProperAdjoint_withLiteralAdjoint e chart φ F hF
  exact ⟨Q, hQ, hDetect, h.forget⟩

end

end EValuesFactorization
