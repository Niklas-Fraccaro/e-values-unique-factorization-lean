import EValuesFactorization.CompatibleDerivedAdjointTower
import EValuesFactorization.ReductiveQuotientUniqueness

/-! The adjoint subalgebra in the original group does not depend on the
choice of an actual reductive quotient. -/

namespace EValuesFactorization.UnitriangularKernelQuotient

noncomputable section

open Function WideE

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

private theorem adjoint_projection_range_le_of_base_le
    {Q S : UnitriangularKernelQuotient k H} (M : Q.AdjointData) (N : S.AdjointData)
    (h : Q.base ≤ S.base) :
    letI := M.hopf
    letI := N.hopf
    (M.projection : M.base →ₐ[k] H).range ≤ (N.projection : N.base →ₐ[k] H).range := by
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : Algebra.FiniteType k S.base := S.finiteType
  letI : IsDomain S.base := Function.Injective.isDomain S.base.val Subtype.val_injective
  letI := M.hopf
  letI := N.hopf
  let j := hopfSubalgebraInclusion Q.isHopf S.isHopf h
  have hj : Injective j := by
    intro x y he
    exact Subtype.ext (show x.val = y.val from congrArg (fun z : S.base => z.val) he)
  have hJ : S.projection.comp j = Q.projection := BialgHom.ext fun _ => rfl
  obtain ⟨f, ⟨_, hSq⟩, _⟩ := existsUnique_derivedAdjointMatrixImage_transition j hj M.model N.model
  have hSquare : N.projection.comp f = M.projection := by
    change (S.projection.comp N.model.isHopf.bialgHom).comp f =
      Q.projection.comp M.model.isHopf.bialgHom
    rw [BialgHom.comp_assoc, hSq, ← BialgHom.comp_assoc, hJ]
  intro x hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨f y, (DFunLike.congr_fun hSquare y).trans hy⟩

/-- The literal adjoint projection ranges agree for any choices of
reductive quotient and matrix representation on the same ambient stage. -/
theorem adjoint_projection_range_eq_of_reductiveData
    {Q S : UnitriangularKernelQuotient k H} (hQ : Q.HasReductiveMatrixData)
    (hS : S.HasReductiveMatrixData) (M : Q.AdjointData) (N : S.AdjointData) :
    letI := M.hopf
    letI := N.hopf
    (M.projection : M.base →ₐ[k] H).range = (N.projection : N.base →ₐ[k] H).range := by
  have h := base_eq_of_reductiveData Q S hQ hS
  exact le_antisymm (adjoint_projection_range_le_of_base_le M N h.le)
    (adjoint_projection_range_le_of_base_le N M h.ge)

end
end EValuesFactorization.UnitriangularKernelQuotient
