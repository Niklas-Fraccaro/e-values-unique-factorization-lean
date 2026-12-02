import EValuesFactorization.UnitriangularLogarithm
import Mathlib.Algebra.Lie.Engel

/-! The Lie algebra of a unitriangular group is solvable. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

namespace UnitriangularHopfPresentation

/-- Every invariant tangent of a unitriangular group lies in a nilpotent Lie algebra. -/
theorem lie_isSolvable (P : UnitriangularHopfPresentation k H n) :
    IsSolvable (hopfInvariantDerivations k H) := by
  let f := hopfLieMatrixHom P.matrix.val P.comul
  have hf : Injective f := hopfLieMatrixHom_injective P.matrix.val P.comul P.generates
  letI : FiniteDimensional k f.range :=
    FiniteDimensional.of_injective f.range.toSubmodule.subtype Subtype.val_injective
  have hN (D : f.range) : IsNilpotent (D : Matrix (Fin n) (Fin n) k) := by
    obtain ⟨E, hE⟩ := f.surjective_rangeRestrict D
    have h := P.tangentMatrix_nilpotent E
    change IsNilpotent (f E) at h
    rw [← hE]
    exact h
  letI : LieRing.IsNilpotent f.range :=
    (LieAlgebra.isNilpotent_iff_forall (R := k)).mpr fun D =>
      LieAlgebra.isNilpotent_ad_of_isNilpotent (hN D)
  have hf' : Injective f.rangeRestrict := by
    intro x y he
    exact hf (congrArg Subtype.val he)
  letI : LieRing.IsNilpotent (hopfInvariantDerivations k H) := hf'.lieAlgebra_isNilpotent
  infer_instance

end UnitriangularHopfPresentation

end

end EValuesFactorization
