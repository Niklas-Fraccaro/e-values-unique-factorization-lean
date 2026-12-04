import EValuesFactorization.ReductiveQuotientUniqueness

/-! A reductive tower can use the prescribed quotient choices of the
arithmetic realizations. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

open Function

universe u

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [IsDomain A] [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- Independently prescribed reductive quotients form the same dominant
kernel square as the quotient obtained from the successor construction. -/
theorem hasDominantKernelTransition_of_reductiveData
    (Q : UnitriangularKernelQuotient k H) (S : UnitriangularKernelQuotient k A)
    (hQ : Q.HasReductiveMatrixData) (hS : S.HasReductiveMatrixData)
    (i : H →ₐc[k] A) (hi : Injective i) :
    Q.HasDominantKernelTransition S i := by
  obtain ⟨S', hS', hTrans⟩ := exists_dominant_successor Q hQ i hi
  have hBase := base_eq_of_reductiveData S' S hS' hS
  have hEq : S' = S := by
    cases S'
    cases S
    cases hBase
    rfl
  exact hEq ▸ hTrans

end EValuesFactorization.UnitriangularKernelQuotient
