import EValuesFactorization.DerivedAdjointHopfImage
import EValuesFactorization.FiniteHopfMatrix
import EValuesFactorization.HopfDominantDifferential
import EValuesFactorization.HopfInvariantDifferentialTransport
import EValuesFactorization.MatrixHopfImageTransition
import WideE.AdjointCentralizerTransport
import WideE.AffineGroupQuotient

/-! Adjoints commute with the injective Hopf transitions of the original stages.
The map on adjoint coordinates is the restriction of the original transition. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped BigOperators Matrix TensorProduct

section DerivedLieMaps

variable {k L S : Type*} [Field k] [LieRing L] [LieRing S] [LieAlgebra k L] [LieAlgebra k S]

/-- The linear map induced by a Lie morphism on the first derived ideals. -/
def derivedLieMap (f : L →ₗ⁅k⁆ S) : derivedSeries k L 1 →ₗ[k] derivedSeries k S 1 :=
  (f.toLinearMap.comp (derivedSeries k L 1).incl.toLinearMap).codRestrict
    (derivedSeries k S 1).toSubmodule fun x =>
      LieIdeal.derivedSeries_map_le (f := f) 1 (LieIdeal.mem_map (f := f) x.property)

private theorem derivedLieMap_surjective (f : L →ₗ⁅k⁆ S) (hf : Surjective f) :
    Surjective (derivedLieMap f) := by
  intro y
  have hy : y.val ∈ (derivedSeries k L 1).map f :=
    (LieIdeal.derivedSeries_map_eq (f := f) 1 hf).symm ▸ y.property
  obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective (f := f) hf hy
  exact ⟨x, Subtype.ext hx⟩

end DerivedLieMaps

universe u

variable {k H A : Type u} {ι κ : Type*} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Matrix coordinates for the adjoint action on the first derived Lie ideal.
The adjoint action is identified with conjugation under the actual invariant
derivation equivalence. -/
structure DerivedAdjointMatrixImage (k H ι : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
    [Fintype ι] [DecidableEq ι] where
  basis : Basis ι k (derivedSeries k (hopfInvariantDerivations k H) 1)
  matrix : Matrix ι ι H
  isHopf : IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) matrix)
  adjoint : (H →ₐ[k] k) → hopfInvariantDerivations k H →ₗ⁅k⁆ hopfInvariantDerivations k H
  adjoint_apply : ∀ p x, adjoint p x =
    hopfLieVectorInvariantDerivations (hopfAdjoint p (hopfLieVectorInvariantDerivations.symm x))
  matrix_apply : ∀ p : H →ₐ[k] k, matrix.map p =
    LinearMap.toMatrix basis basis (derivedLieRestriction (adjoint p))

/-- The literal matrix coordinate algebra of the chosen adjoint model. -/
abbrev DerivedAdjointMatrixImage.base (M : DerivedAdjointMatrixImage k H ι) : Subalgebra k H :=
  matrixHopfCoordinateImage (k := k) M.matrix

/-- The checked coordinates of any faithful matrix representation produce
an adjoint model with the same literal conjugation entries. -/
theorem exists_derivedAdjointMatrixImage
    {ν η : Type*} [Fintype ν] [DecidableEq ν] [Fintype η] [DecidableEq η]
    [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H]
    (U : FiniteHopfMatrix k H ν) (hU : U.Generates)
    (b : Basis η k (HopfCotangent k H))
    (s : Basis ι k (derivedSeries k (hopfInvariantDerivations k H) 1)) :
    ∃ (M : DerivedAdjointMatrixImage k H ι) (c : ι → Matrix ν ν k →ₗ[k] k),
      M.basis = s ∧
      M.matrix = conjugationCoordinateMatrix c (fun j => hopfLieMatrixHom U.matrix.val U.comul (s j).val)
        U.matrix := by
  obtain ⟨c, _, hPoint, hHopf⟩ := exists_hopfDerivedAdjointHopfImage U.matrix U.comul U.counit hU b s
  let Ad (p : H →ₐ[k] k) := hopfAdjointInvariantDerivationsLieEquiv b U.matrix U.comul U.counit hU p
  refine ⟨⟨s, _, hHopf, fun p => (Ad p).toLieHom, ?_, ?_⟩, c, rfl, rfl⟩
  · intro p x
    exact hopfAdjointInvariantDerivationsLieEquiv_apply b U.matrix U.comul U.counit hU p x
  · intro p
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hPoint p i j

private theorem derivedAdjoint_intertwines (q : H →ₐc[k] A)
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ)
    (p : A →ₐ[k] k) (x : hopfInvariantDerivations k A) :
    hopfInvariantDerivationsMap q (N.adjoint p x) =
      M.adjoint (p.comp (q : H →ₐ[k] A)) (hopfInvariantDerivationsMap q x) := by
  let E := hopfLieVectorInvariantDerivations (k := k) (H := H)
  let F := hopfLieVectorInvariantDerivations (k := k) (H := A)
  let r := hopfLiePullback (A := k) (q : H →ₐ[k] A) (BialgHomClass.counitAlgHom_comp q)
  have hd (y : hopfInvariantDerivations k A) : hopfInvariantDerivationsMap q y = E (r (F.symm y)) :=
    congrFun (hopfInvariantDerivationsMap_eq_cotangentPullback q) y
  rw [hd, N.adjoint_apply, F.symm_apply_apply, M.adjoint_apply, hd, E.symm_apply_apply]
  exact congrArg E (hopfLiePullback_adjoint_bialg q p (F.symm x))

set_option maxHeartbeats 1300000 in
/-- Surjectivity on the derived Lie ideals gives a scalar compression.
If the derived differential is an isomorphism its other matrix product
is also the identity. -/
theorem derivedAdjointMatrixImage_compression_of_derived_surjective
    [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    (q : H →ₐc[k] A) (hq : Surjective (derivedLieMap (hopfInvariantDerivationsMap q)))
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ) :
    ∃ (L : Matrix ι κ k) (R : Matrix κ ι k),
      M.matrix.map q = (L.map (algebraMap k A) * N.matrix) * R.map (algebraMap k A) ∧
      (Injective (derivedLieMap (hopfInvariantDerivationsMap q)) → R * L = 1) := by
  let r := derivedLieMap (hopfInvariantDerivationsMap q)
  obtain ⟨s, hs⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  let L := LinearMap.toMatrix N.basis M.basis r
  let R := LinearMap.toMatrix M.basis N.basis s
  have hEval (p : A →ₐ[k] k) :
      M.matrix.map (p.comp (q : H →ₐ[k] A)) = (L * N.matrix.map p) * R := by
    let b := derivedLieRestriction (N.adjoint p)
    let a := derivedLieRestriction (M.adjoint (p.comp (q : H →ₐ[k] A)))
    have hEq : a = (r.comp b).comp s := by
      apply LinearMap.ext
      intro y
      have hsy : r (s y) = y := DFunLike.congr_fun hs y
      calc
        a y = a (r (s y)) := congrArg a hsy.symm
        _ = r (b (s y)) := Subtype.ext (derivedAdjoint_intertwines q M N p (s y).val).symm
    rw [M.matrix_apply, N.matrix_apply]
    change LinearMap.toMatrix M.basis M.basis a = (L * LinearMap.toMatrix N.basis N.basis b) * R
    rw [hEq, LinearMap.toMatrix_comp M.basis N.basis M.basis,
      LinearMap.toMatrix_comp N.basis N.basis M.basis]
  have hInv (hi : Injective r) : R * L = 1 := by
    have hComp : s.comp r = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact hi (DFunLike.congr_fun hs (r x))
    change (LinearMap.toMatrix M.basis N.basis s) * (LinearMap.toMatrix N.basis M.basis r) = 1
    rw [← LinearMap.toMatrix_comp N.basis M.basis N.basis, hComp, LinearMap.toMatrix_id]
  refine ⟨L, R, ?_, hInv⟩
  let W := (L.map (algebraMap k A) * N.matrix) * R.map (algebraMap k A)
  have hMap (p : A →ₐ[k] k) : W.map p = (L * N.matrix.map p) * R := by
    have hL : (L.map (algebraMap k A)).map p = L := Matrix.ext fun i j => p.commutes (L i j)
    have hR : (R.map (algebraMap k A)).map p = R := Matrix.ext fun i j => p.commutes (R i j)
    change ((L.map (algebraMap k A) * N.matrix) * R.map (algebraMap k A)).map p.toRingHom = _
    rw [Matrix.map_mul, Matrix.map_mul]
    exact congrArg₂ (· * ·) (congrArg (· * N.matrix.map p) hL) hR
  apply Matrix.ext
  intro i j
  change q (M.matrix i j) = W i j
  apply Classical.byContradiction
  intro h
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr h)
  apply hp
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun Z : Matrix ι ι k => Z i j) ((hEval p).trans (hMap p).symm))

/-- The actual adjoint entries at the smaller stage are a scalar linear
compression of the adjoint entries at the larger stage. -/
theorem derivedAdjointMatrixImage_compression [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    (q : H →ₐc[k] A) (hq : Surjective (hopfInvariantDerivationsMap q))
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ) :
    ∃ (L : Matrix ι κ k) (R : Matrix κ ι k),
      M.matrix.map q = (L.map (algebraMap k A) * N.matrix) * R.map (algebraMap k A) := by
  obtain ⟨L, R, h, _⟩ := derivedAdjointMatrixImage_compression_of_derived_surjective q
    (derivedLieMap_surjective (hopfInvariantDerivationsMap q) hq) M N
  exact ⟨L, R, h⟩

set_option maxHeartbeats 1300000 in
/-- An injective coordinate transition induces the unique injective
transition of the actual adjoint Hopf images in the original coordinates. -/
theorem existsUnique_derivedAdjointMatrixImage_transition
    [CharZero k] [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k H] [Algebra.FiniteType k A]
    (q : H →ₐc[k] A) (hq : Injective q)
    (M : DerivedAdjointMatrixImage k H ι) (N : DerivedAdjointMatrixImage k A κ) :
    letI : HopfAlgebra k M.base := M.isHopf.hopfAlgebra
    letI : HopfAlgebra k N.base := N.isHopf.hopfAlgebra
    ∃! f : M.base →ₐc[k] N.base, Injective f ∧ N.isHopf.bialgHom.comp f = q.comp M.isHopf.bialgHom := by
  obtain ⟨L, R, h⟩ := derivedAdjointMatrixImage_compression q
    (hopfInvariantDerivationsMap_surjective_of_injective q hq) M N
  exact existsUnique_matrixHopfCoordinateImage_transition q hq M.matrix N.matrix M.isHopf N.isHopf
    (matrixHopfCoordinateImage_le_comap_of_compression q M.matrix N.matrix L R N.isHopf h)

end
end EValuesFactorization
