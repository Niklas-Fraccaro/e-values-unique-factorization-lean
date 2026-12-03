import WideE.SemisimpleEigenbasis
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Basis

/-! Commuting idempotent matrices have a common weight basis. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial

variable {k ι Λ : Type*} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]

private theorem isSemisimple_of_idempotent {V : Type*} [AddCommGroup V] [Module k V]
    (F : Module.End k V) (hF : F * F = F) : F.IsSemisimple := by
  have hC : IsCoprime (Polynomial.X : k[X]) (Polynomial.X - 1) := by
    refine ⟨1, -1, ?_⟩
    ring
  have hX : Squarefree (Polynomial.X - 1 : k[X]) := by
    simpa only [Polynomial.C_1] using (Polynomial.irreducible_X_sub_C (1 : k)).squarefree
  have hSF : Squarefree (Polynomial.X * (Polynomial.X - 1) : k[X]) :=
    squarefree_mul_iff.mpr ⟨hC.isRelPrime, Polynomial.irreducible_X.squarefree, hX⟩
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hSF
  rw [map_mul, map_sub, Polynomial.aeval_X, map_one, mul_sub, mul_one, hF, sub_self]

set_option maxHeartbeats 1500000 in
/-- The common eigenbasis of commuting projections is realized by a
single invertible matrix. -/
theorem exists_matrixUnit_diagonalizing_idempotents (X : Λ → Matrix ι ι k)
    (hComm : ∀ a b, Commute (X a) (X b)) (hIdem : ∀ a, X a * X a = X a) :
    ∃ (P : (Matrix ι ι k)ˣ) (z : ι → Λ → k), ∀ a,
      P.inv * X a * P.val = Matrix.diagonal (fun i => z i a) := by
  classical
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  have hS (a : Λ) : (E (X a)).IsSemisimple := by
    apply isSemisimple_of_idempotent
    rw [← map_mul, hIdem]
  obtain ⟨b₀, d₀, hb₀⟩ := exists_simultaneousEigenbasis_of_isSemisimple (fun a => E (X a))
    (fun a b => (hComm a b).map E.toAlgHom) hS
  let std := Pi.basisFun k ι
  let re := b₀.indexEquiv std
  let b := b₀.reindex re
  let d (i : ι) := d₀ (re.symm i)
  have hb (i : ι) (a : Λ) : E (X a) (b i) = d i a • b i := by
    simpa only [b, d, Basis.reindex_apply] using hb₀ (re.symm i) a
  let P : (Matrix ι ι k)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std, std.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip std⟩
  refine ⟨P, d, fun a => ?_⟩
  change b.toMatrix std * X a * std.toMatrix b = _
  have hX := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b std b std
    (Matrix.toLin std std (X a))
  rw [LinearMap.toMatrix_toLin] at hX
  rw [hX, Matrix.toLin_eq_toLin']
  ext i j
  rw [LinearMap.toMatrix_apply, show Matrix.toLin' (X a) (b j) = d j a • b j from hb j a,
    map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

end

end EValuesFactorization
