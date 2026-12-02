import WideE.HopfLieMap
import WideE.AffineGroupRepresentation
import WideE.HopfLieMatrix
import Mathlib.Data.Matrix.Block

/-! Finite group matrices, their direct sums, and their tangent matrices. -/

namespace EValuesFactorization

noncomputable section

open Function Matrix WideE
open scoped TensorProduct

universe u v w

variable {k H A : Type u} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]

/-- A finite matrix of a representation of an affine Hopf group. -/
structure FiniteHopfMatrix (k H : Type u) (ι : Type v)
    [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] where
  matrix : (Matrix ι ι H)ˣ
  comul : ∀ i j, Coalgebra.comul (R := k) (matrix.val i j) =
    ∑ l, matrix.val i l ⊗ₜ[k] matrix.val l j
  counit : ∀ i j, Coalgebra.counit (R := k) (matrix.val i j) = if i = j then 1 else 0

namespace FiniteHopfMatrix

variable {ι : Type v} {κ : Type w} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix coefficients generate the entire coordinate algebra. -/
def Generates (P : FiniteHopfMatrix k H ι) : Prop :=
  Algebra.adjoin k (Set.range fun ij : ι × ι => P.matrix.val ij.1 ij.2) = ⊤

/-- A finite-type Hopf algebra has a generating group matrix. -/
theorem exists_generating [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (P : FiniteHopfMatrix k H (Fin n)), P.Generates := by
  obtain ⟨n, M, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  exact ⟨n, ⟨M, hΔ, hε⟩, hGen⟩

/-- The coefficients pull back along a morphism of affine groups. -/
def map (P : FiniteHopfMatrix k H ι) (f : H →ₐc[k] A) : FiniteHopfMatrix k A ι := by
  let g := (f : H →ₐ[k] A).toRingHom
  let M := Units.map (g.mapMatrix : Matrix ι ι H →+* Matrix ι ι A).toMonoidHom P.matrix
  refine ⟨M, fun i j => ?_, fun i j => ?_⟩
  · change Coalgebra.comul (R := k) (f (P.matrix.val i j)) =
      ∑ l, f (P.matrix.val i l) ⊗ₜ[k] f (P.matrix.val l j)
    rw [← CoalgHomClass.map_comp_comul_apply (R := k) f, P.comul, map_sum]
    rfl
  · change Coalgebra.counit (R := k) (f (P.matrix.val i j)) = _
    rw [CoalgHomClass.counit_comp_apply (R := k) f, P.counit]

theorem map_tangent (P : FiniteHopfMatrix k H ι) (f : H →ₐc[k] A)
    (D : hopfInvariantDerivations k A) :
    hopfLieMatrix (P.map f).matrix.val D =
      hopfLieMatrix P.matrix.val (hopfInvariantDerivationsMap f D) := by
  ext i j
  exact (hopfInvariantDerivationsMap_counit f D (P.matrix.val i j)).symm

/-- A direct sum is represented by a block-diagonal matrix. -/
def directSum (P : FiniteHopfMatrix k H ι) (Q : FiniteHopfMatrix k H κ) :
    FiniteHopfMatrix k H (ι ⊕ κ) := by
  let W : (Matrix (ι ⊕ κ) (ι ⊕ κ) H)ˣ :=
    ⟨Matrix.fromBlocks P.matrix.val 0 0 Q.matrix.val,
     Matrix.fromBlocks P.matrix.inv 0 0 Q.matrix.inv,
     by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one],
     by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]⟩
  refine ⟨W, fun i j => ?_, fun i j => ?_⟩
  · cases i <;> cases j <;>
      simp [W, Fintype.sum_sum_type, P.comul, Q.comul]
  · cases i <;> cases j <;> simp [W, P.counit, Q.counit]

/-- The tangent of a direct sum is the direct sum of the tangents. -/
theorem directSum_tangent (P : FiniteHopfMatrix k H ι) (Q : FiniteHopfMatrix k H κ)
    (D : hopfInvariantDerivations k H) :
    hopfLieMatrix (P.directSum Q).matrix.val D =
      Matrix.fromBlocks (hopfLieMatrix P.matrix.val D) 0 0 (hopfLieMatrix Q.matrix.val D) := by
  ext i j
  cases i <;> cases j <;> simp [hopfLieMatrix, directSum]

/-- Adding another representation preserves generation by the original coefficients. -/
theorem directSum_generates_left (P : FiniteHopfMatrix k H ι) (Q : FiniteHopfMatrix k H κ)
    (hP : P.Generates) : (P.directSum Q).Generates := by
  unfold Generates at hP ⊢
  rw [← top_le_iff, ← hP]
  apply Algebra.adjoin_mono
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨⟨Sum.inl i, Sum.inl j⟩, rfl⟩

end FiniteHopfMatrix

end

end EValuesFactorization
