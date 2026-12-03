import EValuesFactorization.AffineBigCellFactorial
import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.ReductiveBigCell

/-! Factorial principal opens on the actual reductive quotients of the tower. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

noncomputable section

open LieAlgebra WideE
open scoped Matrix

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H]

/-- Every reductive quotient in the compatible tower has a factorial principal open. -/
theorem exists_factorialLocalization (Q : UnitriangularKernelQuotient k H)
    (hQ : Q.HasReductiveMatrixData) :
    ∃ (a : Q.base) (ha : a ≠ 0),
      letI := away_isDomain ha
      UniqueFactorizationMonoid (Localization.Away a) := by
  letI := Q.isHopf.hopfAlgebra
  letI := Q.finiteType
  obtain ⟨⟨J, hK, hComp⟩, ⟨ι, _, _, P, hGen, hDiag⟩, _⟩ := hQ
  apply exists_factorialLocalization_of_reductiveLie J P.matrix P.comul P.counit hGen hK hComp
  intro D hD hN
  obtain ⟨d, hd⟩ := hDiag D hD
  obtain ⟨n, hn⟩ := hN
  rw [hd, Matrix.diagonal_pow] at hn
  have hd0 (i : ι) : d i = 0 := by
    have h := congrArg (fun M : Matrix ι ι k => M i i) hn
    change (Matrix.diagonal (d ^ n)) i i = (0 : Matrix ι ι k) i i at h
    rw [Matrix.diagonal_apply_eq, Matrix.zero_apply] at h
    exact IsNilpotent.eq_zero ⟨n, h⟩
  apply hopfLieMatrixHom_injective P.matrix.val P.comul hGen
  change hopfLieMatrix P.matrix.val D = (hopfLieMatrixHom P.matrix.val P.comul) 0
  rw [LieHom.map_zero, hd, funext hd0, Matrix.diagonal_zero]

/-- In particular, the embedded reductive stage is normal. -/
theorem isIntegrallyClosed_of_reductiveMatrixData (Q : UnitriangularKernelQuotient k H)
    (hQ : Q.HasReductiveMatrixData) : IsIntegrallyClosed Q.base := by
  letI := Q.isHopf.hopfAlgebra
  letI := Q.finiteType
  obtain ⟨a, ha, hFactorial⟩ := Q.exists_factorialLocalization hQ
  exact isIntegrallyClosed_of_factorial_principalOpen k ha hFactorial

end

end EValuesFactorization.UnitriangularKernelQuotient
