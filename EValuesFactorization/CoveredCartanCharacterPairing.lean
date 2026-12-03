import EValuesFactorization.CartanCorootPairingLift
import EValuesFactorization.DiagonalCharacterLatticeGenerators
import EValuesFactorization.HopfInvariantDifferentialTransport

/-! The integral Cartan pairings on the enlarged lattice give the actual lifted coroot directions. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H H' W W' ι ι' : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  [AddCommGroup W] [AddCommGroup W'] [Fintype ι] [DecidableEq ι] [DecidableEq ι']

set_option maxHeartbeats 1500000 in
/-- Compatibility on the old characters forces the infinitesimal torus
point of the enlarged pairing to be the specified coroot upstairs. Its
matrix in the new weight basis reads the enlarged pairing at the new weights. -/
theorem hopfLieMatrix_diagonal_of_transferredCartanPairing
    (U : Matrix ι ι H) (U' : Matrix ι' ι' H')
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U ij.1 ij.2) = ⊤)
    (d : ι → W) (d' : ι' → W')
    (π : H →ₐc[k] diagonalWeightAlgebra k d)
    (π' : H' →ₐc[k] diagonalWeightAlgebra k d')
    (hTorus : ∀ i j, π (U i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hTorus' : ∀ i j, π' (U' i j) = if i = j then diagonalWeightMonomial k d' i else 0)
    (i : diagonalCharacterLattice d →+ diagonalCharacterLattice d')
    (j : H →ₐc[k] H') (hj : Injective (hopfInvariantDerivationsMap j))
    (hSquare : π'.comp j = (MonoidAlgebra.mapDomainBialgHom k i.toMultiplicative).comp π)
    (D' : hopfInvariantDerivations k H') (q : W' →+ ℤ)
    (ν : diagonalCharacterLattice d →+ ℤ)
    (hPair : ∀ a, q ((i a).val) = ν a)
    (hMatrix : hopfLieMatrix U (hopfInvariantDerivationsMap j D') =
      Matrix.diagonal (fun l => (ν (diagonalCharacter d l) : k))) :
    hopfLieMatrix U' D' = Matrix.diagonal (fun l => (q (d' l) : k)) := by
  let Q' := diagonalWeightAlgebra k d'
  let qk := (Int.castAddHom k).comp q
  let p : HopfInfinitesimalPoint k Q' k := ⟨diagonalWeightInfinitesimalPoint d' qk,
    diagonalWeightInfinitesimalPoint_fst d' qk⟩
  let x := (hopfInfinitesimalPointEquiv k Q' k).symm p
  let v : hopfInvariantDerivations k Q' := hopfLieVectorInvariantDerivations x
  have hRead (a : Q') : Bialgebra.counitAlgHom k Q' (v.val a) = (p.val a).snd := by
    have hp : hopfLieInfinitesimalPoint x = p.val :=
      congrArg Subtype.val ((hopfInfinitesimalPointEquiv k Q' k).apply_symm_apply p)
    rw [hopfLieVectorInvariantDerivations_counit, ← hp, hopfLieInfinitesimalPoint_snd]
  have hReadMonomial (a : diagonalCharacterLattice d') :
      Bialgebra.counitAlgHom k Q' (v.val (MonoidAlgebra.of k _ (Multiplicative.ofAdd a))) =
        (q a.val : k) :=
    (hRead _).trans (congrArg TrivSqZeroExt.snd
      (diagonalWeightInfinitesimalPoint_of d' qk (Multiplicative.ofAdd a)))
  let φ := MonoidAlgebra.mapDomainBialgHom k i.toMultiplicative
  have hMonomial (l : ι) : φ (diagonalWeightMonomial k d l) =
      MonoidAlgebra.of k _ (Multiplicative.ofAdd (i (diagonalCharacter d l))) := by
    change Finsupp.mapDomain i.toMultiplicative (Finsupp.single _ (1 : k)) = _
    rw [Finsupp.mapDomain_single]
    rfl
  have hD : hopfInvariantDerivationsMap π' v = D' := by
    apply hj
    rw [← hopfInvariantDerivationsMap_comp_apply, hSquare,
      hopfInvariantDerivationsMap_comp_apply]
    apply hopfLieMatrixHom_injective U hΔ hGen
    change hopfLieMatrix U (hopfInvariantDerivationsMap π (hopfInvariantDerivationsMap φ v)) =
      hopfLieMatrix U (hopfInvariantDerivationsMap j D')
    rw [hMatrix]
    ext l m
    change Bialgebra.counitAlgHom k H
      ((hopfInvariantDerivationsMap π (hopfInvariantDerivationsMap φ v)).val (U l m)) = _
    rw [hopfInvariantDerivationsMap_counit, hopfInvariantDerivationsMap_counit, hTorus,
      Matrix.diagonal_apply]
    by_cases h : l = m
    · rw [if_pos h, if_pos h, hMonomial, hReadMonomial, hPair]
    · rw [if_neg h, if_neg h, map_zero, map_zero, map_zero]
  rw [← hD]
  ext l m
  change Bialgebra.counitAlgHom k H'
    ((hopfInvariantDerivationsMap π' v).val (U' l m)) = _
  rw [hopfInvariantDerivationsMap_counit, hTorus', Matrix.diagonal_apply]
  by_cases h : l = m
  · rw [if_pos h, if_pos h]
    exact hReadMonomial (diagonalCharacter d' l)
  · rw [if_neg h, if_neg h, map_zero, map_zero]

variable {J J' : Type*}

/-- Dual characters on the enlarged lattice give the primitive condition
for every integral pairing read from the opposite simple coroot matrices. -/
theorem primitivePairings_of_transferredCartanCharacters
    (U' : Matrix ι' ι' H') (d' : ι' → W')
    (e : diagonalCharacterLattice d' ≃+ W') (he : ∀ a, e a = a.val)
    (s : J' ≃ J) (D : J' → hopfInvariantDerivations k H')
    (q : J → W' →+ ℤ) (χ : J → W')
    (hχ₁ : ∀ i, q i (χ i) = 1) (hχ₀ : ∀ i j, i ≠ j → q j (χ i) = 0)
    (hD : ∀ i, hopfLieMatrix U' (D i) = Matrix.diagonal (fun l => (q (s i) (d' l) : k))) :
    ∀ ν : J' → diagonalCharacterLattice d' →+ ℤ,
      (∀ i l, (ν i (diagonalCharacter d' l) : k) = hopfLieMatrix U' (-D i) l l) →
      ∃ χ' : J' → diagonalCharacterLattice d',
        (∀ i, ν i (χ' i) = 1) ∧ ∀ i j, i ≠ j → ν j (χ' i) = 0 := by
  intro ν hν
  let ψ (i : J') := (-(q (s i))).comp e.toAddMonoidHom
  have hψ (i : J') : ν i = ψ i := by
    apply diagonalCharacterLattice_addHom_ext d'
    intro l
    apply (Int.cast_injective : Injective (fun a : ℤ => (a : k)))
    rw [hν]
    have hNeg : hopfLieMatrix U' (-D i) l l = -(hopfLieMatrix U' (D i) l l) :=
      map_neg (Bialgebra.counitAlgHom k H') ((D i).val (U' l l))
    change hopfLieMatrix U' (-D i) l l = ((-q (s i) (e (diagonalCharacter d' l)) : ℤ) : k)
    rw [hNeg, hD, he, Int.cast_neg, Matrix.diagonal_apply_eq]
    rfl
  refine ⟨fun i => e.symm (-(χ (s i))), ?_, ?_⟩
  · intro i
    rw [hψ]
    change -q (s i) (e (e.symm (-(χ (s i))))) = 1
    rw [e.apply_symm_apply, map_neg, neg_neg, hχ₁]
  · intro i j h
    rw [hψ]
    change -q (s j) (e (e.symm (-(χ (s i))))) = 0
    rw [e.apply_symm_apply, map_neg, neg_neg]
    exact hχ₀ _ _ fun h' => h (s.injective h')

end

end EValuesFactorization
