import EValuesFactorization.CharacterKernelAdjointRestriction
import EValuesFactorization.LiteralDerivedAdjointCoordinates
import EValuesFactorization.ReductiveAdjointChoice

/-! Identification of a marked arithmetic adjoint injection on the
original numerical character fiber. -/

namespace EValuesFactorization.HasLiteralDerivedAdjointCoordinates

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k C H D A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing C] [HopfAlgebra k C] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing D] [HopfAlgebra k D] [CommRing A] [HopfAlgebra k A]

local notation "𝔤" => hopfInvariantDerivations k H
local notation "𝔰" => derivedSeries k 𝔤 1

/-- The marked injection into the ambient reductive group has adjoint
coordinate range on the actual character fiber. -/
theorem range_comp_characterKernel_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {i : D →ₐc[k] H} (hi : HasLiteralDerivedAdjointCoordinates i)
    (c : C →ₐc[k] H) [IsDomain (H ⧸ hopfKernelIdeal c)]
    [IsKilling k 𝔰] (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hChar : 𝔰 ≤ (hopfInvariantDerivationsMap c).ker)
    (hDetect : ∀ x : 𝔤, x ∈ center k 𝔤 → hopfInvariantDerivationsMap c x = 0 → x = 0)
    (N : letI := (hopfKernelIdeal_isHopf c).quotientHopf
      DerivedAdjointMatrixImage k (H ⧸ hopfKernelIdeal c) κ) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    (((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i : D →ₐc[k] (H ⧸ hopfKernelIdeal c)) :
      D →ₐ[k] (H ⧸ hopfKernelIdeal c)).range = N.base := by
  letI := (hopfKernelIdeal_isHopf c).quotientHopf
  let π := (hopfKernelIdeal_isHopf c).quotientBialgHom
  obtain ⟨_, M, hM⟩ := hi
  change ((π : H →ₐ[k] (H ⧸ hopfKernelIdeal c)).comp (i : D →ₐ[k] H)).range = N.base
  rw [AlgHom.range_comp, hM]
  exact derivedAdjointMatrixImage_base_map_eq_characterKernel c hSplit hChar hDetect M N

/-- In the original character kernel square the range of the marked
arithmetic adjoint injection is the image of the fiber adjoint subalgebra
under the prescribed coordinate map. -/
theorem range_comp_characterKernelProjection_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {i : D →ₐc[k] H} (hi : HasLiteralDerivedAdjointCoordinates i)
    (c : C →ₐc[k] H) [IsDomain (H ⧸ hopfKernelIdeal c)] (b : C →ₐc[k] A)
    [IsKilling k 𝔰] (hSplit : IsCompl 𝔰 (center k 𝔤))
    (hChar : 𝔰 ≤ (hopfInvariantDerivationsMap c).ker)
    (hDetect : ∀ x : 𝔤, x ∈ center k 𝔤 → hopfInvariantDerivationsMap c x = 0 → x = 0)
    (N : letI := (hopfKernelIdeal_isHopf c).quotientHopf
      DerivedAdjointMatrixImage k (H ⧸ hopfKernelIdeal c) κ)
    (q : H →ₐc[k] A) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    ∀ (r : (H ⧸ hopfKernelIdeal c) →ₐc[k] (A ⧸ hopfKernelIdeal b)),
      r.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
        (hopfKernelIdeal_isHopf b).quotientBialgHom.comp q →
      ((((hopfKernelIdeal_isHopf b).quotientBialgHom.comp q).comp i :
        D →ₐc[k] (A ⧸ hopfKernelIdeal b)) : D →ₐ[k] (A ⧸ hopfKernelIdeal b)).range =
        N.base.map (r : (H ⧸ hopfKernelIdeal c) →ₐ[k] (A ⧸ hopfKernelIdeal b)) := by
  letI := (hopfKernelIdeal_isHopf c).quotientHopf
  letI := (hopfKernelIdeal_isHopf b).quotientHopf
  intro r hr
  rw [← hr, BialgHom.comp_assoc]
  change ((r : (H ⧸ hopfKernelIdeal c) →ₐ[k] (A ⧸ hopfKernelIdeal b)).comp
    (((hopfKernelIdeal_isHopf c).quotientBialgHom.comp i) :
      D →ₐ[k] (H ⧸ hopfKernelIdeal c))).range = _
  rw [AlgHom.range_comp, hi.range_comp_characterKernel_eq c hSplit hChar hDetect N]

/-- A marked literal adjoint projection agrees in the original stage
with the adjoint model of any other actual reductive quotient. -/
theorem range_comp_reductiveChoice_eq [IsDomain A] [Algebra.FiniteType k A]
    {Q S : UnitriangularKernelQuotient k A} (hQ : Q.HasReductiveMatrixData)
    (hS : S.HasReductiveMatrixData) (N : S.AdjointData) :
    letI := Q.isHopf.hopfAlgebra
    letI := N.hopf
    ∀ (i : D →ₐc[k] Q.base), HasLiteralDerivedAdjointCoordinates i →
      ((Q.projection.comp i : D →ₐc[k] A) : D →ₐ[k] A).range =
        (N.projection : N.base →ₐ[k] A).range := by
  letI := Q.isHopf.hopfAlgebra
  letI := N.hopf
  intro i hi
  obtain ⟨n, M, hM⟩ := hi
  let P : Q.AdjointData := ⟨n, M⟩
  letI := P.hopf
  have hP : ((Q.projection.comp i : D →ₐc[k] A) : D →ₐ[k] A).range =
      (P.projection : P.base →ₐ[k] A).range := by
    change ((Q.projection : Q.base →ₐ[k] A).comp (i : D →ₐ[k] Q.base)).range =
      ((Q.projection : Q.base →ₐ[k] A).comp M.base.val).range
    rw [AlgHom.range_comp, hM, Subalgebra.range_comp_val]
  exact hP.trans (UnitriangularKernelQuotient.adjoint_projection_range_eq_of_reductiveData hQ hS P N)

end
end EValuesFactorization.HasLiteralDerivedAdjointCoordinates
