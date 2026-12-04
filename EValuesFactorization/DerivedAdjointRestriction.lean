import EValuesFactorization.DerivedAdjointHopfTransition

/-! A coordinate map inducing an isomorphism on the first derived Lie ideals
preserves the literal adjoint subalgebra, even when it is a quotient map. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix

universe u

variable {k H A : Type u} {ι κ : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [IsDomain A] [Algebra.FiniteType k A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1300000 in
/-- Equality of the actual adjoint subalgebras after restricting coordinates
through a map inducing an isomorphism on the derived Lie ideals. -/
theorem derivedAdjointMatrixImage_base_map_eq_of_derived_bijective
    (q : H →ₐc[k] A) (hq : Bijective (derivedLieMap (hopfInvariantDerivationsMap q)))
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ) :
    M.base.map (q : H →ₐ[k] A) = N.base := by
  obtain ⟨L, R, hForward, hInverse⟩ :=
    derivedAdjointMatrixImage_compression_of_derived_surjective q hq.surjective M N
  let l := L.map (algebraMap k A)
  let r := R.map (algebraMap k A)
  let W := M.matrix.map q
  have hOne : r * l = (1 : Matrix κ κ A) := by
    change (R.map (algebraMap k A)) * (L.map (algebraMap k A)) = 1
    rw [← Matrix.map_mul, hInverse hq.injective, Matrix.map_one] <;> simp
  have hReverse : N.matrix = (r * W) * l := by
    change W = (l * N.matrix) * r at hForward
    rw [hForward, ← Matrix.mul_assoc r (l * N.matrix) r, ← Matrix.mul_assoc r l N.matrix,
      Matrix.mul_assoc ((r * l) * N.matrix) r l, hOne, Matrix.one_mul, Matrix.mul_one]
  letI : HopfAlgebra k M.base := M.isHopf.hopfAlgebra
  have hW : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) W) := by
    change IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) (M.matrix.map q))
    rw [← matrixHopfCoordinateImage_map q M.matrix]
    have hRange : M.base.map (q : H →ₐ[k] A) =
        ((q.comp M.isHopf.bialgHom : M.base →ₐc[k] A) : M.base →ₐ[k] A).range := by
      ext x
      change (∃ a : H, a ∈ M.base ∧ q a = x) ↔ ∃ a : M.base, q a.val = x
      constructor
      · rintro ⟨a, ha, he⟩
        exact ⟨⟨a, ha⟩, he⟩
      · rintro ⟨a, ha⟩
        exact ⟨a.val, a.property, ha⟩
    rw [hRange]
    exact isHopfSubalgebra_bialgHom_range (q.comp M.isHopf.bialgHom)
  apply le_antisymm
  · apply Subalgebra.map_le.mpr
    exact matrixHopfCoordinateImage_le_comap_of_compression q M.matrix N.matrix L R N.isHopf hForward
  · rw [matrixHopfCoordinateImage_map q M.matrix]
    exact matrixHopfCoordinateImage_le_comap_of_compression (BialgHom.id k A)
      N.matrix W R L hW hReverse

end
end EValuesFactorization
