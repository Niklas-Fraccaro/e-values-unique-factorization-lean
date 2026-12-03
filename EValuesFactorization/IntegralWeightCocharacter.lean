import WideE.DiagonalDerivationTorus
import WideE.HopfLieMatrix
import Mathlib.Algebra.Polynomial.Laurent

/-! Integral diagonal tangent weights define an actual one-parameter torus. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H ι : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- The diagonal action by integral weights is an actual point over the
Laurent polynomial ring, as needed for a rank-one root calculation. -/
theorem exists_integralWeightCocharacter (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (D : hopfInvariantDerivations k H) (w : ι → ℤ)
    (hD : hopfLieMatrix U.val D = Matrix.diagonal (fun i => (w i : k))) :
    ∃ γ : H →ₐ[k] LaurentPolynomial k, ∀ i j,
      γ (U.val i j) = if i = j then LaurentPolynomial.T (w i) else 0 := by
  classical
  let s (i : ι) : k := w i
  have hWeights (i j : ι) : D.val (U.val i j) = s j • U.val i j := by
    rw [hopfInvariantDerivation_matrixCoefficient U.val hΔ D, hD]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq, Algebra.smul_def, mul_comm]
    · intro l _ hl
      rw [Matrix.diagonal_apply_ne _ hl, map_zero, mul_zero]
    · exact fun h => (h (Finset.mem_univ j)).elim
  obtain ⟨f, _, hf⟩ := exists_diagonalDerivationTorus U hΔ hε hGen D.val s hWeights
  let Z := Int.castAddHom k
  have hLe : diagonalCharacterLattice s ≤ Z.range := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, rfl⟩
  let e : ℤ ≃+ Z.range := AddEquiv.ofBijective Z.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), Z.rangeRestrict_surjective⟩
  let η : diagonalCharacterLattice s →+ ℤ := e.symm.toAddMonoidHom.comp (AddSubgroup.inclusion hLe)
  have hη (i : ι) : η (diagonalCharacter s i) = w i := by
    apply e.injective
    change e (e.symm (AddSubgroup.inclusion hLe (diagonalCharacter s i))) = e (w i)
    rw [e.apply_symm_apply]
    rfl
  let c : diagonalCharacterAlgebra s ≃ₐ[k] AddMonoidAlgebra k (diagonalCharacterLattice s) :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv
      (R := k) (k := k) (G := diagonalCharacterLattice s)).symm
  let p : AddMonoidAlgebra k (diagonalCharacterLattice s) →ₐ[k] LaurentPolynomial k :=
    AddMonoidAlgebra.mapDomainAlgHom k k η
  have hMon (i : ι) : c (diagonalCharacterMonomial s i) =
      AddMonoidAlgebra.single (diagonalCharacter s i) 1 := by
    apply c.symm.injective
    rw [c.symm_apply_apply]
    exact (Finsupp.equivMapDomain_single _ _ _).symm
  refine ⟨p.comp (c.toAlgHom.comp (f : H →ₐ[k] diagonalCharacterAlgebra s)), ?_⟩
  intro i j
  change p (c (f (U.val i j))) = _
  rw [hf]
  split_ifs
  · rw [hMon]
    change Finsupp.mapDomain η (Finsupp.single (diagonalCharacter s i) 1) = _
    rw [Finsupp.mapDomain_single, hη]
    rfl
  · simp

end

end EValuesFactorization
