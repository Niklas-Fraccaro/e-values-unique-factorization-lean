import EValuesFactorization.IntegralWeightCocharacter
import EValuesFactorization.RankOneDiagonal
import WideE.LaurentEtaleFiber

/-! Integral coroot evaluations on the literal diagonal character lattice. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k W ι : Type*} [Field k] [CharZero k] [AddCommGroup W]

/-- An additive functional which is integral on the generating weights
defines an integer-valued pairing on the entire literal character lattice. -/
theorem exists_diagonalWeightPairing (d : ι → W) (q : W →+ k) (w : ι → ℤ)
    (hw : ∀ i, q (d i) = (w i : k)) :
    ∃ ν : diagonalCharacterLattice d →+ ℤ,
      (∀ a, (ν a : k) = q a.val) ∧ ∀ i, ν (diagonalCharacter d i) = w i := by
  let Z := Int.castAddHom k
  have hLe : diagonalCharacterLattice d ≤ Z.range.comap q := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨w i, (hw i).symm⟩
  let f : diagonalCharacterLattice d →+ Z.range :=
    (q.comp (diagonalCharacterLattice d).subtype).codRestrict Z.range fun a => hLe a.prop
  let e : ℤ ≃+ Z.range := AddEquiv.ofBijective Z.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), Z.rangeRestrict_surjective⟩
  let ν := e.symm.toAddMonoidHom.comp f
  have hν (a : diagonalCharacterLattice d) : (ν a : k) = q a.val :=
    congrArg Subtype.val (e.apply_symm_apply (f a))
  exact ⟨ν, hν, fun i => Int.cast_injective ((hν _).trans (hw i))⟩

omit [CharZero k] in
/-- The literal Cartan cocharacter reads a lattice pairing as a Laurent monomial. -/
def diagonalWeightCocharacter (d : ι → W) (ν : diagonalCharacterLattice d →+ ℤ) :
    diagonalWeightAlgebra k d →ₐ[k] LaurentPolynomial k :=
  MonoidAlgebra.lift k _ _ {
    toFun := fun a => LaurentPolynomial.T (ν a.toAdd)
    map_one' := by change LaurentPolynomial.T (ν 0) = _; rw [map_zero, LaurentPolynomial.T_zero]
    map_mul' := fun a b => by
      change LaurentPolynomial.T (ν (a.toAdd + b.toAdd)) =
        LaurentPolynomial.T (ν a.toAdd) * LaurentPolynomial.T (ν b.toAdd)
      rw [map_add, LaurentPolynomial.T_add] }

omit [CharZero k] in
@[simp] theorem diagonalWeightCocharacter_of (d : ι → W) (ν : diagonalCharacterLattice d →+ ℤ)
    (a : diagonalCharacterLattice d) :
    diagonalWeightCocharacter d ν (MonoidAlgebra.of k _ (Multiplicative.ofAdd a)) =
      LaurentPolynomial.T (ν a) :=
  MonoidAlgebra.lift_of _ _

omit [CharZero k] in
@[simp] theorem diagonalWeightCocharacter_eval_of (d : ι → W) (ν : diagonalCharacterLattice d →+ ℤ)
    (a : diagonalCharacterLattice d) (t : kˣ) :
    ((laurentEvalAlg t).comp (diagonalWeightCocharacter d ν))
      (MonoidAlgebra.of k _ (Multiplicative.ofAdd a)) = ↑(t ^ (ν a)) := by
  rw [AlgHom.comp_apply, diagonalWeightCocharacter_of]
  exact LaurentPolynomial.eval₂_T _ _ _

variable {H : Type*} [CommRing H] [Algebra k H] [Fintype ι] [DecidableEq ι]

omit [CharZero k] in
/-- A point with the prescribed integral diagonal action factors through the
literal Cartan torus by evaluation of its integer-valued pairing. -/
theorem point_eq_diagonalWeightCocharacter_of_matrix
    (U : Matrix ι ι H) (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (d : ι → W) (π : H →ₐ[k] diagonalWeightAlgebra k d)
    (hπ : ∀ i j, π (U i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (ν : diagonalCharacterLattice d →+ ℤ) (w : ι → ℤ) (hw : ∀ i, ν (diagonalCharacter d i) = w i)
    (t : kˣ) (z : H →ₐ[k] k) (hz : U.map z = integralWeightDiagonal w t) :
    z = ((laurentEvalAlg t).comp (diagonalWeightCocharacter d ν)).comp π := by
  apply AlgHom.ext_of_adjoin_eq_top hGen
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have he : z (U i j) = integralWeightDiagonal w t i j :=
    congrArg (fun M : Matrix ι ι k => M i j) hz
  rw [he, integralWeightDiagonal, Matrix.diagonal_apply, AlgHom.comp_apply, hπ]
  split_ifs
  · rw [diagonalWeightMonomial, diagonalWeightCocharacter_eval_of, hw]
  · rw [map_zero]

end

end EValuesFactorization
