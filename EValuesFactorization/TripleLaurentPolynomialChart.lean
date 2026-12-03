import EValuesFactorization.BigCellLaurent

/-! Polynomial unipotent factors and the literal split torus give a chart
that is a principal open of affine space. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

variable {k A C W α β η : Type*} [Field k] [CommRing A] [Algebra k A]
  [CommRing C] [Algebra k C] [AddCommGroup W]

set_option maxHeartbeats 1500000 in
/-- The literal triple tensor chart has polynomial coordinates on the two
outside factors and Laurent coordinates on the middle factor. -/
def tripleLaurentPolynomialChart (l : A ≃ₐ[k] MvPolynomial α k)
    (r : C ≃ₐ[k] MvPolynomial β k) (b : Basis η ℤ W) :
    ((A ⊗[k] AddMonoidAlgebra k W) ⊗[k] C) ≃ₐ[k]
      MvPolynomial β (MvPolynomial α (LaurentLattice η k)) := by
  let R := LaurentLattice η k
  let e : AddMonoidAlgebra k W ≃ₐ[k] R := AddMonoidAlgebra.domCongr k k b.repr.toAddEquiv
  let c := (Algebra.TensorProduct.congr l e).trans
    (Algebra.TensorProduct.comm k (MvPolynomial α k) R)
  let u := c.trans ((MvPolynomial.algebraTensorAlgEquiv k R).restrictScalars k)
  exact (Algebra.TensorProduct.congr u r).trans
    ((MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial α R)).restrictScalars k)

/-- In a finite torus lattice, the whole triple chart is the localization of a
polynomial ring at one nonzero element. -/
theorem exists_triplePolynomialAwayChart [Fintype η]
    (l : A ≃ₐ[k] MvPolynomial α k) (r : C ≃ₐ[k] MvPolynomial β k) (b : Basis η ℤ W) :
    ∃ d : MvPolynomial ((β ⊕ α) ⊕ η) k, d ≠ 0 ∧
      Nonempty (((A ⊗[k] AddMonoidAlgebra k W) ⊗[k] C) ≃ₐ[k] Localization.Away d) := by
  let h := tripleLaurentPolynomialChart l r b
  let t := (MvPolynomial.sumAlgEquiv (LaurentLattice η k) β α).restrictScalars k
  obtain ⟨d, hd, ⟨e⟩⟩ := exists_polynomialAway_of_polynomialLaurent (k := k) (α := β ⊕ α) (ι := η)
  exact ⟨d, hd, ⟨(h.trans t.symm).trans e.symm⟩⟩

end EValuesFactorization
