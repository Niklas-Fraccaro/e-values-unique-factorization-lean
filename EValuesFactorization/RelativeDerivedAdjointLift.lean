import EValuesFactorization.DerivedAdjointAutomorphismDescent
import EValuesFactorization.DerivedAdjointCenterFree
import EValuesFactorization.DerivedAdjointHopfImage
import EValuesFactorization.DerivedAdjointLieKernelEquality
import EValuesFactorization.FiniteHopfMatrix
import EValuesFactorization.LiteralDerivedAdjointCoordinates

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix TensorProduct

universe u v

variable {k H : Type u} {ι η μ : Type v} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype μ] [DecidableEq μ]

set_option maxHeartbeats 1300000 in
/-- The literal derived adjoint coordinate algebra has trivial point center
and admits regular restriction of maps with bijective differential. -/
theorem exists_relativeDerivedAdjointLift_withModel
    (V : FiniteHopfMatrix k H ι) (hV : V.Generates)
    (b : Basis η k (HopfCotangent k H))
    (s : Basis μ k (derivedSeries k (hopfInvariantDerivations k H) 1))
    (hSplit : IsCompl (derivedSeries k (hopfInvariantDerivations k H) 1)
      (center k (hopfInvariantDerivations k H))) :
    ∃ (M : DerivedAdjointMatrixImage k H μ) (D : Type u) (ringD : CommRing D),
      letI : CommRing D := ringD
      ∃ (hopfD : HopfAlgebra k D) (_domD : IsDomain D) (_ftD : Algebra.FiniteType k D),
        letI : HopfAlgebra k D := hopfD
        ∃ i : D →ₐc[k] H, Injective i ∧
          (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k H) ∧
          (letI : Group (D →ₐ[k] k) := hopfPointGroup
           Subgroup.center (D →ₐ[k] k) = ⊥) ∧
          (i : D →ₐ[k] H).range = M.base ∧
          ∀ R : H →ₐc[k] H, Bijective (hopfInvariantDerivationsMap R) →
            ∃ S : D →ₐc[k] D, i.comp S = R.comp i := by
  obtain ⟨c, hCoord, hPoint, hHopf⟩ :=
    exists_hopfDerivedAdjointHopfImage V.matrix V.comul V.counit hV b s
  let M := hopfLieMatrixHom V.matrix.val V.comul
  let A := conjugationCoordinateMatrix c (fun j => M (s j).val) V.matrix
  let D := matrixHopfCoordinateImage (k := k) A
  letI : HopfAlgebra k D := hHopf.hopfAlgebra
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  have hDom : IsDomain D := Function.Injective.isDomain D.val Subtype.val_injective
  have hFinite : Algebra.FiniteType k D := (D.fg_iff_finiteType).mp (Subalgebra.fg_def.mpr
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  let i : D →ₐc[k] H := hHopf.bialgHom
  have hi : Injective i := Subtype.val_injective
  have hCenter : Subgroup.center (D →ₐ[k] k) = ⊥ :=
    derivedAdjointPoint_center_eq_bot V.matrix V.comul V.counit hV hSplit b s c hCoord hPoint hHopf
  have hKer : (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k H) :=
    derivedAdjointLieKernel_eq_center V.matrix V.comul V.counit hSplit s c hCoord hHopf
  have hRestriction (R : H →ₐc[k] H) (hR : Bijective (hopfInvariantDerivationsMap R)) :
      ∃ S : D →ₐc[k] D, i.comp S = R.comp i :=
    exists_derivedAdjointBialgRestriction V.matrix V.comul V.counit hV b s c hPoint hHopf R hR
  let Ad (p : H →ₐ[k] k) := hopfAdjointInvariantDerivationsLieEquiv b V.matrix V.comul V.counit hV p
  have hMatrix (p : H →ₐ[k] k) :
      A.map p = LinearMap.toMatrix s s (derivedLieRestriction (Ad p).toLieHom) := by
    apply Matrix.ext
    intro x y
    rw [LinearMap.toMatrix_apply]
    exact hPoint p x y
  let M' : DerivedAdjointMatrixImage k H μ :=
    ⟨s, A, hHopf, fun p => (Ad p).toLieHom,
      hopfAdjointInvariantDerivationsLieEquiv_apply b V.matrix V.comul V.counit hV, hMatrix⟩
  have hLiteral : (i : D →ₐ[k] H).range = M'.base := by
    ext x
    change (∃ y : D, y.val = x) ↔ x ∈ D
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨M', D, inferInstance, hHopf.hopfAlgebra, hDom, hFinite, i,
    hi, hKer, hCenter, hLiteral, hRestriction⟩

/-- The derived adjoint coordinate algebra with its tangent kernel
and regular restriction maps. -/
theorem exists_relativeDerivedAdjointLift
    (V : FiniteHopfMatrix k H ι) (hV : V.Generates)
    (b : Basis η k (HopfCotangent k H))
    (s : Basis μ k (derivedSeries k (hopfInvariantDerivations k H) 1))
    (hSplit : IsCompl (derivedSeries k (hopfInvariantDerivations k H) 1)
      (center k (hopfInvariantDerivations k H))) :
    ∃ (D : Type u) (ringD : CommRing D),
      letI : CommRing D := ringD
      ∃ (hopfD : HopfAlgebra k D) (_domD : IsDomain D) (_ftD : Algebra.FiniteType k D),
        letI : HopfAlgebra k D := hopfD
        ∃ i : D →ₐc[k] H, Injective i ∧
          (hopfInvariantDerivationsMap i).ker = center k (hopfInvariantDerivations k H) ∧
          (letI : Group (D →ₐ[k] k) := hopfPointGroup
           Subgroup.center (D →ₐ[k] k) = ⊥) ∧
          ∀ R : H →ₐc[k] H, Bijective (hopfInvariantDerivationsMap R) →
            ∃ S : D →ₐc[k] D, i.comp S = R.comp i := by
  obtain ⟨_, D, ringD, hopfD, domD, ftD, i, hi, hKer, hCenter, _, hRestriction⟩ :=
    exists_relativeDerivedAdjointLift_withModel V hV b s hSplit
  exact ⟨D, ringD, hopfD, domD, ftD, i, hi, hKer, hCenter, hRestriction⟩

end
end EValuesFactorization
