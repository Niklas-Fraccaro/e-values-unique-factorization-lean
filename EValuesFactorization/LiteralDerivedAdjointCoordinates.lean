import EValuesFactorization.DerivedAdjointHopfTransition

/-! A coordinate-ring certificate for the adjoint model inside its
prescribed ambient Hopf algebra. -/

namespace EValuesFactorization

noncomputable section

universe u

variable {k D H : Type u} [Field k]
  [CommRing D] [HopfAlgebra k D] [CommRing H] [HopfAlgebra k H]

/-- The range of the given injection is the literal derived adjoint
coordinate subalgebra in the original ambient group. -/
def HasLiteralDerivedAdjointCoordinates (i : D →ₐc[k] H) : Prop :=
  ∃ (n : ℕ) (M : DerivedAdjointMatrixImage k H (Fin n)),
    (i : D →ₐ[k] H).range = M.base

end
end EValuesFactorization
