import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.DerivedAdjointHopfTransition

/-! The quotient transitions of an integral affine group tower restrict to
the derived adjoint coordinate rings. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE

universe u

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]

namespace UnitriangularKernelQuotient

/-- An adjoint model over a prescribed actual reductive quotient. -/
structure AdjointData (Q : UnitriangularKernelQuotient k H) where
  dimension : ℕ
  model : letI := Q.isHopf.hopfAlgebra
    DerivedAdjointMatrixImage k Q.base (Fin dimension)

/-- The literal derived adjoint subalgebra inside the reductive quotient. -/
abbrev AdjointData.base {Q : UnitriangularKernelQuotient k H} (M : Q.AdjointData) :
    Subalgebra k Q.base :=
  letI := Q.isHopf.hopfAlgebra
  M.model.base

/-- The induced Hopf structure on the original adjoint coordinates. -/
def AdjointData.hopf {Q : UnitriangularKernelQuotient k H} (M : Q.AdjointData) :
    HopfAlgebra k M.base :=
  letI := Q.isHopf.hopfAlgebra
  M.model.isHopf.hopfAlgebra

/-- The adjoint quotient map in the original stage coordinates. -/
def AdjointData.projection {Q : UnitriangularKernelQuotient k H} (M : Q.AdjointData) :
    letI := M.hopf
    M.base →ₐc[k] H := by
  letI := Q.isHopf.hopfAlgebra
  letI := M.hopf
  exact Q.projection.comp M.model.isHopf.bialgHom

omit [CharZero k] in
set_option maxHeartbeats 1300000 in
/-- The chosen reductive quotient admits its derived adjoint model without
altering its projection to the original stage. -/
theorem exists_adjointData [IsDomain H] (Q : UnitriangularKernelQuotient k H) :
    Nonempty Q.AdjointData := by
  letI := Q.isHopf.hopfAlgebra
  letI : IsDomain Q.base := Function.Injective.isDomain Q.base.val Subtype.val_injective
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : FiniteDimensional k (HopfCotangent k Q.base) := hopfCotangent_finiteDimensional k Q.base
  let L := hopfInvariantDerivations k Q.base
  letI : FiniteDimensional k L :=
    (hopfLieVectorInvariantDerivations (k := k) (H := Q.base)).finiteDimensional
  let dL := derivedSeries k L 1
  letI : FiniteDimensional k dL :=
    FiniteDimensional.of_injective dL.toSubmodule.subtype Subtype.val_injective
  obtain ⟨_, V, hV⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := Q.base)
  let b := Module.finBasis k (HopfCotangent k Q.base)
  let s := Module.finBasis k dL
  obtain ⟨M, _, _, _⟩ := exists_derivedAdjointMatrixImage V hV b s
  exact ⟨⟨Module.finrank k dL, M⟩⟩

/-- The original quotient transition, its map on unitriangular kernels,
and the map between the actual derived adjoint coordinate rings. -/
def HasDominantAdjointTransition {Q : UnitriangularKernelQuotient k H}
    {S : UnitriangularKernelQuotient k A} (M : Q.AdjointData) (N : S.AdjointData)
    (i : H →ₐc[k] A) : Prop :=
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  letI := (hopfKernelIdeal_isHopf Q.projection).quotientHopf
  letI := (hopfKernelIdeal_isHopf S.projection).quotientHopf
  letI := M.hopf
  letI := N.hopf
  ∃ (r : Q.base →ₐc[k] S.base) (h : i.comp Q.projection = S.projection.comp r),
    Injective r ∧ Injective (hopfKernelMap Q.projection S.projection i r h) ∧
      ∃ f : M.base →ₐc[k] N.base, Injective f ∧
        N.model.isHopf.bialgHom.comp f = r.comp M.model.isHopf.bialgHom ∧
        N.projection.comp f = i.comp M.projection

set_option maxHeartbeats 1300000 in
/-- A compatible reductive square gives the literal commuting adjoint
square for any adjoint models chosen at its ends. -/
theorem HasDominantKernelTransition.adjoint
    [IsDomain A] {Q : UnitriangularKernelQuotient k H} {S : UnitriangularKernelQuotient k A}
    {i : H →ₐc[k] A} (h : Q.HasDominantKernelTransition S i)
    (M : Q.AdjointData) (N : S.AdjointData) :
    HasDominantAdjointTransition M N i := by
  letI := Q.isHopf.hopfAlgebra
  letI := S.isHopf.hopfAlgebra
  letI : Algebra.FiniteType k Q.base := Q.finiteType
  letI : Algebra.FiniteType k S.base := S.finiteType
  letI : IsDomain S.base := Function.Injective.isDomain S.base.val Subtype.val_injective
  letI := M.hopf
  letI := N.hopf
  obtain ⟨r, hr, hir, hKer⟩ := h
  obtain ⟨f, ⟨hf, hSq⟩, _⟩ :=
    existsUnique_derivedAdjointMatrixImage_transition r hir M.model N.model
  have hAmbient : N.projection.comp f = i.comp M.projection := by
    change (S.projection.comp N.model.isHopf.bialgHom).comp f =
      i.comp (Q.projection.comp M.model.isHopf.bialgHom)
    rw [BialgHom.comp_assoc, hSq, ← BialgHom.comp_assoc, ← hr, BialgHom.comp_assoc]
  exact ⟨r, hr, hir, hKer, f, hf, hSq, hAmbient⟩

set_option maxHeartbeats 1300000 in
/-- The actual adjoint projections can be chosen compatibly along the
same reductive and unitriangular quotient tower. -/
theorem exists_dominant_adjoint_tower
    (H : ℕ → Type u) [∀ n, CommRing (H n)] [∀ n, IsDomain (H n)]
    [∀ n, HopfAlgebra k (H n)] [∀ n, Algebra.FiniteType k (H n)]
    (i : ∀ n, H n →ₐc[k] H (n + 1)) (hi : ∀ n, Injective (i n)) :
    ∃ (Q : ∀ n, UnitriangularKernelQuotient k (H n)) (M : ∀ n, (Q n).AdjointData),
      (∀ n, (Q n).HasReductiveMatrixData) ∧
      ∀ n, HasDominantAdjointTransition (M n) (M (n + 1)) (i n) := by
  obtain ⟨Q, hQ, hK⟩ := exists_dominant_reductive_tower H i hi
  let M (n : ℕ) : (Q n).AdjointData := Classical.choice (exists_adjointData (Q n))
  exact ⟨Q, M, hQ, fun n => (hK n).adjoint (M n) (M (n + 1))⟩

end UnitriangularKernelQuotient

end
end EValuesFactorization
