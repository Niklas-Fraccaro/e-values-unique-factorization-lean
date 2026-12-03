import WideE.AffineGroupRepresentation

/-! The literal absolute polynomial chart provides a faithful matrix model. -/

namespace EValuesFactorization

open WideE
open scoped BigOperators Polynomial TensorProduct

universe u

variable {k G H : Type u} {σ : Type*} [Field k] [CommRing H] [Algebra k H]
  [Algebra.FiniteType k H] [CommRing G] [HopfAlgebra k G] [Finite σ]

/-- The polynomial algebra on each of the finitely many absolute branches
makes the chart a finite-type algebra. -/
theorem finiteType_of_absolutePolynomialDeckChart (chart : G ≃ₐ[k] (σ → H[X])) :
    Algebra.FiniteType k G := by
  letI : Algebra.FiniteType k H[X] :=
    Algebra.FiniteType.trans (S := H) inferInstance (Algebra.FiniteType.polynomial H)
  letI : Module.Finite H[X] (σ → H[X]) := inferInstance
  letI : Algebra.FiniteType k (σ → H[X]) :=
    Algebra.FiniteType.trans (S := H[X]) inferInstance inferInstance
  exact Algebra.FiniteType.equiv inferInstance chart.symm

/-- A faithful generating Hopf matrix can be selected on the same
absolute coordinate algebra as the given polynomial deck chart. -/
theorem exists_generatingHopfMatrix_of_absolutePolynomialDeckChart
    (chart : G ≃ₐ[k] (σ → H[X])) :
    ∃ (n : ℕ) (U : (Matrix (Fin n) (Fin n) G)ˣ),
      (∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j) ∧
      (∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0) ∧
      Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => U.val ij.1 ij.2) = ⊤ := by
  letI : Algebra.FiniteType k G := finiteType_of_absolutePolynomialDeckChart chart
  exact exists_generatingHopfMatrix k G

end EValuesFactorization
