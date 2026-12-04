import EValuesFactorization.ActualHopfSubalgebraMaps
import EValuesFactorization.MatrixHopfCoordinateImage

/-! A linear compression of regular matrix coordinates gives a transition
of their literal Hopf images. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped BigOperators Matrix

variable {k H A ι κ : Type*} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [Fintype ι] [Fintype κ]

/-- Every Hopf map commutes with the antipode on the original coordinates. -/
private theorem antipode_comp_hopfMap (q : H →ₐc[k] A) :
    (hopfAntipodeAlgHom k A).comp (q : H →ₐ[k] A) =
      (q : H →ₐ[k] A).comp (hopfAntipodeAlgHom k H) := by
  letI : Group (A →ₐ[k] A) := hopfPointGroup
  letI : Group (H →ₐ[k] A) := hopfPointGroup
  exact (hopfPointPrecompose (A := A) q).map_inv (AlgHom.id k A)

omit [Fintype ι] [Fintype κ] in
/-- Taking the matrix Hopf image commutes with the image under an actual
coordinate map. -/
theorem matrixHopfCoordinateImage_map (q : H →ₐc[k] A) (U : Matrix ι ι H) :
    (matrixHopfCoordinateImage (k := k) U).map (q : H →ₐ[k] A) =
      matrixHopfCoordinateImage (k := k) (U.map q) := by
  have hS (i j : ι) : hopfAntipodeAlgHom k A (q (U i j)) = q (hopfAntipodeAlgHom k H (U i j)) :=
    AlgHom.congr_fun (antipode_comp_hopfMap q) (U i j)
  apply le_antisymm
  · apply Subalgebra.map_le.mpr
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
    · change q (hopfAntipodeAlgHom k H (U i j)) ∈ matrixHopfCoordinateImage (k := k) (U.map q)
      rw [← hS]
      exact Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)
  · apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨U i j, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩), rfl⟩
    · exact ⟨hopfAntipodeAlgHom k H (U i j), Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩), (hS i j).symm⟩

omit [Fintype ι] in
/-- The pullback of a scalar linear compression belongs to the matrix
coordinate subalgebra, including the inverse coordinates. -/
theorem matrixHopfCoordinateImage_le_comap_of_compression
    (q : H →ₐc[k] A) (U : Matrix ι ι H) (V : Matrix κ κ A)
    (L : Matrix ι κ k) (R : Matrix κ ι k)
    (hV : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) V))
    (h : U.map q = (L.map (algebraMap k A) * V) * R.map (algebraMap k A)) :
    matrixHopfCoordinateImage (k := k) U ≤
      (matrixHopfCoordinateImage (k := k) V).comap (q : H →ₐ[k] A) := by
  let D := matrixHopfCoordinateImage (k := k) V
  have hEntry (i j : κ) : V i j ∈ D := Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hPull (i j : ι) : q (U i j) ∈ D := by
    rw [show q (U i j) = ((L.map (algebraMap k A) * V) * R.map (algebraMap k A)) i j from
      congrArg (fun M : Matrix ι ι A => M i j) h]
    rw [Matrix.mul_apply]
    refine D.sum_mem fun r _ => D.mul_mem ?_ (D.algebraMap_mem (R r j))
    rw [Matrix.mul_apply]
    exact D.sum_mem fun s _ => D.mul_mem (D.algebraMap_mem (L i s)) (hEntry s r)
  apply Algebra.adjoin_le
  rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact hPull i j
  · change q (hopfAntipodeAlgHom k H (U i j)) ∈ D
    have hs := AlgHom.congr_fun (antipode_comp_hopfMap q) (U i j)
    change hopfAntipodeAlgHom k A (q (U i j)) = q (hopfAntipodeAlgHom k H (U i j)) at hs
    rw [← hs]
    exact hV.antipode ⟨q (U i j), hPull i j⟩

omit [Fintype ι] [Fintype κ] in
/-- Restriction of an injective ambient transition gives the unique
injective transition on the prescribed matrix Hopf images. -/
theorem existsUnique_matrixHopfCoordinateImage_transition
    (q : H →ₐc[k] A) (hq : Injective q) (U : Matrix ι ι H) (V : Matrix κ κ A)
    (hU : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) U))
    (hV : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) V))
    (h : matrixHopfCoordinateImage (k := k) U ≤
      (matrixHopfCoordinateImage (k := k) V).comap (q : H →ₐ[k] A)) :
    let D := matrixHopfCoordinateImage (k := k) U
    let E := matrixHopfCoordinateImage (k := k) V
    letI : HopfAlgebra k D := hU.hopfAlgebra
    letI : HopfAlgebra k E := hV.hopfAlgebra
    ∃! f : D →ₐc[k] E, Injective f ∧ hV.bialgHom.comp f = q.comp hU.bialgHom := by
  let D := matrixHopfCoordinateImage (k := k) U
  let E := matrixHopfCoordinateImage (k := k) V
  letI : HopfAlgebra k D := hU.hopfAlgebra
  letI : HopfAlgebra k E := hV.hopfAlgebra
  let f : D →ₐc[k] E :=
    bialgHom_codRestrictHopfSubalgebra (q.comp hU.bialgHom) hV (fun x => h x.property)
  have hSquare : hV.bialgHom.comp f = q.comp hU.bialgHom := by
    apply BialgHom.ext
    intro x
    rfl
  refine ⟨f, ⟨?_, hSquare⟩, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply hq
    exact congrArg Subtype.val he
  · intro g hg
    apply BialgHom.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (hg.2.trans hSquare.symm) x

end
end EValuesFactorization
