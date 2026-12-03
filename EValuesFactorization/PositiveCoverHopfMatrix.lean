import WideE.AffineGroupRepresentation

/-! The generating representation can be chosen in positive rank. -/

noncomputable section

namespace EValuesFactorization

open WideE TensorProduct
open scoped TensorProduct Matrix

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

set_option maxHeartbeats 850000 in
/-- A generating representation of rank zero can be replaced by the
trivial rank-one representation. All positive-rank choices are retained. -/
theorem exists_positiveGeneratingHopfMatrix :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ),
      (∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j) ∧
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ := by
  obtain ⟨d, U, hD, _, hGen⟩ := exists_generatingHopfMatrix k H
  cases d with
  | succ d => exact ⟨d, U, hD, hGen⟩
  | zero =>
    let V : (Matrix (Fin 1) (Fin 1) H)ˣ := 1
    have hOne (i j : Fin 1) : V.val i j = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) H) i j = 1
      rw [Subsingleton.elim j i, Matrix.one_apply_eq]
    refine ⟨0, V, ?_, ?_⟩
    · intro i j
      simp only [hOne, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      change (1 : H) ⊗ₜ[k] (1 : H) = ∑ _ : Fin 1, (1 : H) ⊗ₜ[k] (1 : H)
      rw [Fin.sum_univ_one]
    · apply top_unique
      rw [← hGen]
      apply Algebra.adjoin_mono
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact i.elim0

end EValuesFactorization
