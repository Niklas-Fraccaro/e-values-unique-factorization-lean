import EValuesFactorization.FiniteHopfMatrix
import EValuesFactorization.ReductivePairCoordinateImage
import WideE.SemisimpleEigenbasis

/-! Generating group matrices for the common image of two Hopf quotients. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped Matrix TensorProduct

universe u v w

section Diagonal

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Diagonal tangent matrices are semisimple. -/
theorem matrixDiagonal_isSemisimple (d : ι → k) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (Matrix.diagonal d)) := by
  apply isSemisimple_of_eigenbasis _ (Pi.basisFun k ι) d
  intro i
  rw [Pi.basisFun_apply]
  change Matrix.diagonal d *ᵥ Pi.single i (1 : k) = d i • Pi.single i (1 : k)
  exact (Matrix.diagonal_mulVec_single d i 1).trans (Pi.single_smul' i (d i) 1)

end Diagonal

section PairMatrix

variable {k U V H : Type u} [Field k]
  [CommRing U] [HopfAlgebra k U] [CommRing V] [HopfAlgebra k V] [CommRing H] [HopfAlgebra k H]
  {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The two representations pull back to the common image and form a direct sum there. -/
def pairCoordinateMatrix (f : U →ₐc[k] H) (g : V →ₐc[k] H)
    (P : FiniteHopfMatrix k U ι) (Q : FiniteHopfMatrix k V κ) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    FiniteHopfMatrix k (PairCoordinateImage f g) (ι ⊕ κ) := by
  letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
  exact (P.map (pairCoordinateLeftBialgHom f g)).directSum (Q.map (pairCoordinateRightBialgHom f g))

set_option maxHeartbeats 850000 in
/-- The direct sum generates the common image if both of the starting representations generate. -/
theorem pairCoordinateMatrix_generates (f : U →ₐc[k] H) (g : V →ₐc[k] H)
    (P : FiniteHopfMatrix k U ι) (Q : FiniteHopfMatrix k V κ) (hP : P.Generates) (hQ : Q.Generates) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    (pairCoordinateMatrix f g P Q).Generates := by
  let C := PairCoordinateImage f g
  letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
  let M := pairCoordinateMatrix f g P Q
  let a := pairCoordinateLeftBialgHom f g
  let b := pairCoordinateRightBialgHom f g
  let T := Algebra.adjoin k (Set.range fun ij : (ι ⊕ κ) × (ι ⊕ κ) => M.matrix.val ij.1 ij.2)
  have ha (x : U) : a x ∈ T := by
    change x ∈ T.comap (a : U →ₐ[k] C)
    have h : Algebra.adjoin k (Set.range fun ij : ι × ι => P.matrix.val ij.1 ij.2) ≤
        T.comap (a : U →ₐ[k] C) := by
      apply Algebra.adjoin_le
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨⟨Sum.inl i, Sum.inl j⟩, rfl⟩
    rw [hP] at h
    exact h (by simp)
  have hb (x : V) : b x ∈ T := by
    change x ∈ T.comap (b : V →ₐ[k] C)
    have h : Algebra.adjoin k (Set.range fun ij : κ × κ => Q.matrix.val ij.1 ij.2) ≤
        T.comap (b : V →ₐ[k] C) := by
      apply Algebra.adjoin_le
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact Algebra.subset_adjoin ⟨⟨Sum.inr i, Sum.inr j⟩, rfl⟩
    rw [hQ] at h
    exact h (by simp)
  change T = ⊤
  apply top_unique
  intro x hx
  clear hx
  let F := (pairCoordinateAlgHom f g).rangeRestrict
  obtain ⟨z, hz⟩ := x.property
  have h : F z = x := Subtype.ext hz
  rw [← h]
  clear h hz x
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact T.zero_mem
  | add y z hy hz => rw [map_add]; exact T.add_mem hy hz
  | tmul x y =>
    have hF : F (x ⊗ₜ[k] y) = a x * b y := by
      apply Subtype.ext
      change pairCoordinateAlgHom f g (x ⊗ₜ[k] y) =
        (pairCoordinateLeft f g x : H) * (pairCoordinateRight f g y : H)
      rw [pairCoordinateAlgHom_tmul, pairCoordinateLeft_val, pairCoordinateRight_val]
    rw [hF]
    exact T.mul_mem (ha x) (hb y)

variable [CharZero k] [IsAlgClosed k]
  [Algebra.FiniteType k U] [Algebra.FiniteType k V] [IsDomain H]

set_option maxHeartbeats 1050000 in
/-- When both projections are dominant, the direct sum has diagonal central
tangents if the two original representations have that property. -/
theorem pairCoordinateMatrix_center_diagonal (f : U →ₐc[k] H) (g : V →ₐc[k] H)
    (hf : Injective f) (hg : Injective g) (P : FiniteHopfMatrix k U ι) (Q : FiniteHopfMatrix k V κ)
    (hP : ∀ D ∈ center k (hopfInvariantDerivations k U), ∃ d : ι → k,
      hopfLieMatrix P.matrix.val D = Matrix.diagonal d)
    (hQ : ∀ D ∈ center k (hopfInvariantDerivations k V), ∃ d : κ → k,
      hopfLieMatrix Q.matrix.val D = Matrix.diagonal d) :
    letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
    ∀ D ∈ center k (hopfInvariantDerivations k (PairCoordinateImage f g)), ∃ d : ι ⊕ κ → k,
      hopfLieMatrix (pairCoordinateMatrix f g P Q).matrix.val D = Matrix.diagonal d := by
  let C := PairCoordinateImage f g
  letI := (pairCoordinateImage_isHopf f g).hopfAlgebra
  letI : Algebra.FiniteType k C := pairCoordinateImage_finiteType f g
  let a := pairCoordinateLeftBialgHom f g
  let b := pairCoordinateRightBialgHom f g
  have ha : Injective a := by
    intro x y he
    apply hf
    have h := congrArg (fun z : C => (z : H)) he
    exact (pairCoordinateLeft_val f g x).symm.trans (h.trans (pairCoordinateLeft_val f g y))
  have hb : Injective b := by
    intro x y he
    apply hg
    have h := congrArg (fun z : C => (z : H)) he
    exact (pairCoordinateRight_val f g x).symm.trans (h.trans (pairCoordinateRight_val f g y))
  intro D hD
  have hCentral {L : Type u} [LieRing L] [LieAlgebra k L]
      (j : hopfInvariantDerivations k C →ₗ⁅k⁆ L) (hj : Surjective j) : j D ∈ center k L := by
    apply (LieModule.mem_maxTrivSubmodule k L L _).mpr
    intro x
    obtain ⟨y, rfl⟩ := hj x
    rw [← LieHom.map_lie, (LieModule.mem_maxTrivSubmodule k _ _ D).mp hD y, LieHom.map_zero]
  obtain ⟨d, hd⟩ := hP _ (hCentral _ (hopfInvariantDerivationsMap_surjective_of_injective a ha))
  obtain ⟨e, he⟩ := hQ _ (hCentral _ (hopfInvariantDerivationsMap_surjective_of_injective b hb))
  refine ⟨Sum.elim d e, ?_⟩
  change hopfLieMatrix ((P.map a).directSum (Q.map b)).matrix.val D = _
  rw [FiniteHopfMatrix.directSum_tangent, FiniteHopfMatrix.map_tangent,
    FiniteHopfMatrix.map_tangent, hd, he]
  ext i j
  cases i <;> cases j <;> simp [Matrix.diagonal_apply]

end PairMatrix

end

end EValuesFactorization
