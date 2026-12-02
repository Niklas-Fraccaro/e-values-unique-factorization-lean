import EValuesFactorization.FiniteHopfMatrix
import WideE.HopfLieJordan

/-! A semisimple quotient tangent has a semisimple lift in any chosen representation. -/

namespace EValuesFactorization

noncomputable section

open Function Matrix WideE

universe u v w

section BlockMatrices

variable {k : Type u} [Field k] {ι : Type v} {κ : Type w}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def blockSumAlgHom :
    Matrix ι ι k × Matrix κ κ k →ₐ[k] Matrix (ι ⊕ κ) (ι ⊕ κ) k where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_add' x y := by simp [Matrix.fromBlocks_add]
  map_mul' x y := by simp [Matrix.fromBlocks_multiply]
  commutes' c := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.algebraMap_matrix_apply]

private theorem blockSumAlgHom_injective :
    Injective (blockSumAlgHom (k := k) (ι := ι) (κ := κ)) := by
  intro x y he
  apply Prod.ext
  · exact congrArg Matrix.toBlocks₁₁ he
  · exact congrArg Matrix.toBlocks₂₂ he

private theorem semisimple_of_blockSum (A : Matrix ι ι k) (B : Matrix κ κ k)
    (h : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (Matrix.fromBlocks A 0 0 B))) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' A) ∧
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' B) := by
  let F : Matrix ι ι k × Matrix κ κ k →ₐ[k] Module.End k (ι ⊕ κ → k) :=
    (Matrix.toLinAlgEquiv' : _ ≃ₐ[k] _).toAlgHom.comp blockSumAlgHom
  have hF : Injective F := Matrix.toLinAlgEquiv'.injective.comp blockSumAlgHom_injective
  let p := minpoly k (F (A, B))
  have hp : Squarefree p := h.minpoly_squarefree
  have hZero : Polynomial.aeval (A, B) p = 0 := by
    apply hF
    rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  let L : Matrix ι ι k × Matrix κ κ k →ₐ[k] Module.End k (ι → k) :=
    (Matrix.toLinAlgEquiv' : _ ≃ₐ[k] _).toAlgHom.comp (AlgHom.fst _ _ _)
  let R : Matrix ι ι k × Matrix κ κ k →ₐ[k] Module.End k (κ → k) :=
    (Matrix.toLinAlgEquiv' : _ ≃ₐ[k] _).toAlgHom.comp (AlgHom.snd _ _ _)
  constructor
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    change Polynomial.aeval (L (A, B)) p = 0
    rw [Polynomial.aeval_algHom_apply, hZero, map_zero]
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp
    change Polynomial.aeval (R (A, B)) p = 0
    rw [Polynomial.aeval_algHom_apply, hZero, map_zero]

private theorem nilpotent_of_blockSum (A : Matrix ι ι k) (B : Matrix κ κ k)
    (h : IsNilpotent (Matrix.fromBlocks A 0 0 B)) : IsNilpotent A ∧ IsNilpotent B := by
  let F := blockSumAlgHom (k := k) (ι := ι) (κ := κ)
  have hN : IsNilpotent (A, B) :=
    (IsNilpotent.map_iff (f := F.toRingHom) blockSumAlgHom_injective).mp h
  exact ⟨hN.map (AlgHom.fst k _ _), hN.map (AlgHom.snd k _ _)⟩

end BlockMatrices

section Lift

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 850000 in
/-- A tangent semisimple in a faithful quotient representation lifts to a
tangent semisimple in any prescribed representation of the source. -/
theorem exists_semisimple_tangent_lift (q : Q →ₐc[k] H) (hq : Surjective (hopfInvariantDerivationsMap q))
    (P : FiniteHopfMatrix k Q ι) (hP : P.Generates)
    (T : FiniteHopfMatrix k H κ) (D : hopfInvariantDerivations k Q)
    (hD : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix P.matrix.val D))) :
    ∃ E : hopfInvariantDerivations k H, hopfInvariantDerivationsMap q E = D ∧
      Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix T.matrix.val E)) := by
  obtain ⟨E, hE⟩ := hq D
  obtain ⟨n, V, hV⟩ := FiniteHopfMatrix.exists_generating (k := k) (H := H)
  let U := V.directSum T
  let W := U.directSum (P.map q)
  have hW : W.Generates := U.directSum_generates_left _ (V.directSum_generates_left T hV)
  obtain ⟨S, N, he, hS, hN, hComm⟩ :=
    exists_hopfLieMatrix_jordanDecomposition W.matrix W.comul W.counit hW E
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix (U.directSum (P.map q)).matrix.val S)) at hS
  rw [FiniteHopfMatrix.directSum_tangent] at hS
  obtain ⟨hSU, hSP⟩ := semisimple_of_blockSum _ _ hS
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (hopfLieMatrix (V.directSum T).matrix.val S)) at hSU
  rw [FiniteHopfMatrix.directSum_tangent] at hSU
  have hST := (semisimple_of_blockSum _ _ hSU).2
  change IsNilpotent (hopfLieMatrix (U.directSum (P.map q)).matrix.val N) at hN
  rw [FiniteHopfMatrix.directSum_tangent] at hN
  have hNP := (nilpotent_of_blockSum _ _ hN).2
  rw [FiniteHopfMatrix.map_tangent] at hSP hNP
  let ρ := (hopfLieMatrixHom P.matrix.val P.comul).comp (hopfInvariantDerivationsMap q)
  let F : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have hC : Commute (F (ρ S)) (F (ρ N)) := by
    apply Commute.map _ F.toAlgHom
    change ρ S * ρ N = ρ N * ρ S
    apply sub_eq_zero.mp
    change ⁅ρ S, ρ N⁆ = 0
    rw [← LieHom.map_lie, hComm, LieHom.map_zero]
  have hAdd : F (ρ E) = F (ρ S) + F (ρ N) := by
    rw [he, LieHom.map_add, map_add]
  have hCS : Commute (F (ρ E)) (F (ρ S)) := hAdd ▸
    ((Commute.refl (F (ρ S))).add_left hC.symm)
  have hSE : (F (ρ E)).IsSemisimple := by
    change Module.End.IsSemisimple (F (hopfLieMatrix P.matrix.val (hopfInvariantDerivationsMap q E)))
    rw [hE]
    exact hD
  have hSN : (F (ρ N)).IsSemisimple := by
    have h := Module.End.IsSemisimple.sub_of_commute hCS hSE hSP
    rwa [hAdd, add_sub_cancel_left] at h
  have hZero : F (ρ N) = 0 := Module.End.eq_zero_of_isNilpotent_isSemisimple (hNP.map F.toAlgHom) hSN
  have hNQ : hopfInvariantDerivationsMap q N = 0 := by
    apply hopfLieMatrixHom_injective P.matrix.val P.comul hP
    apply F.injective
    rw [LieHom.map_zero, map_zero]
    exact hZero
  refine ⟨S, ?_, hST⟩
  rwa [he, LieHom.map_add, hNQ, add_zero] at hE

end Lift

end

end EValuesFactorization
