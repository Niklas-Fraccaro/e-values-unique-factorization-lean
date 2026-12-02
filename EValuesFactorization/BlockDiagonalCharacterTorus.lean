import EValuesFactorization.BlockDiagonalCharacterDescent
import EValuesFactorization.ReductiveCharacterTorus
import WideE.AffineGroupRepresentation
import WideE.CenterBlockDiagonal

/-! The diagonal-block quotient of a generating Hopf matrix has a character-detecting torus. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE
open scoped TensorProduct

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1300000 in
/-- A finite-type Hopf domain has an explicitly presented diagonal-block quotient,
with a split torus detecting all characters of that quotient. -/
theorem exists_blockDiagonalCharacterTorus :
    ∃ (n : ℕ) (U : (Matrix (Fin n) (Fin n) H)ˣ)
      (r : ℕ) (b : Fin n → Fin r) (P : (Matrix (Fin n) (Fin n) k)ˣ),
      let V := conjugateMatrixUnit P U
      ∃ (hΔV : ∀ i j, Coalgebra.comul (R := k) (V.val i j) = ∑ l, V.val i l ⊗ₜ[k] V.val l j)
        (hUpper : V.val.BlockTriangular b),
        (∀ i j, Coalgebra.counit (R := k) (V.val i j) = if i = j then 1 else 0) ∧
        Monotone b ∧
        Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => V.val ij.1 ij.2) = ⊤ ∧
        let Q := blockDiagonalAlgebra (k := k) b V.val
        letI := (blockDiagonalAlgebra_isHopf b V.val hΔV hUpper).hopfAlgebra
        let j : Q →ₐ[k] H := blockDiagonalQuotientMap b V.val hΔV hUpper
        letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
        Module.FaithfullyFlat Q H ∧
        ∃ (l m : ℕ) (d : blockDiagonalGeneratingIndex b → (Fin l ⊕ Fin m) → k)
          (f : Q →ₐc[k] diagonalWeightAlgebra k d),
          Function.Surjective f ∧ Function.Injective (splitTorusCharacterRestriction k f) ∧
          (∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (diagonalCharacterLattice d))) ∧
          ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ
            (Additive (normalizedGrouplikeUnits (k := k) (H := Q)))) := by
  obtain ⟨n, U, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  obtain ⟨r, b, P, hΔV, hεV, hUpper, hmono, hGenV, hΔW, hεW, hGenW, hK, hCompl, _, hNil⟩ :=
    exists_reductiveBlockDiagonalQuotient_with_matrix U hΔ hε hGen
  let V := conjugateMatrixUnit P U
  let Q := blockDiagonalAlgebra (k := k) b V.val
  letI := (blockDiagonalAlgebra_isHopf b V.val hΔV hUpper).hopfAlgebra
  letI : Algebra.FiniteType k Q := blockDiagonalAlgebra_finiteType b V.val
  letI : IsDomain Q := inferInstance
  let W := blockDiagonalQuotientGeneratingUnit b V.val hΔV hUpper hεV
  obtain ⟨l, m, _, d, f, hf, _, hi, hTorus, hCharacters⟩ :=
    exists_reductiveCharacterTorus W hΔW hεW hGenW hK hCompl hNil
  exact ⟨n, U, r, b, P, hΔV, hUpper, hεV, hmono, hGenV,
    blockDiagonalQuotient_faithfullyFlat b V.val hΔV hUpper, l, m, d, f, hf, hi, hTorus,
    hCharacters⟩

set_option maxHeartbeats 1300000 in
/-- The split torus in the actual diagonal-block quotient detects every
character of the original group via its unique descent to this quotient. -/
theorem exists_characterDetectingBlockQuotientTorus :
    ∃ (Q : Subalgebra k H) (hQ : IsHopfSubalgebra Q),
      letI := hQ.hopfAlgebra
      let j : Q →ₐc[k] H := hQ.bialgHom
      letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
      Module.FaithfullyFlat Q H ∧
      ∃ (ι : Type) (l m : ℕ) (d : ι → (Fin l ⊕ Fin m) → k)
        (f : Q →ₐc[k] diagonalWeightAlgebra k d)
        (e : normalizedGrouplikeUnits (k := k) (H := Q) ≃*
          normalizedGrouplikeUnits (k := k) (H := H)),
        Function.Surjective f ∧
        (∀ g, e g = hopfCharacterRestriction j g) ∧
        Function.Injective ((splitTorusCharacterRestriction k f).comp e.symm.toMonoidHom) ∧
        (∃ n : ℕ, Nonempty (Basis (Fin n) ℤ (diagonalCharacterLattice d))) ∧
        ∃ n : ℕ, Nonempty (Basis (Fin n) ℤ
          (Additive (normalizedGrouplikeUnits (k := k) (H := H)))) := by
  obtain ⟨_, U, _, b, P, hΔ, hUpper, hε, hb, hGen, hFlat, l, m, d, f, hf, hi, hTorus, hQBasis⟩ :=
    exists_blockDiagonalCharacterTorus (k := k) (H := H)
  let V := conjugateMatrixUnit P U
  let Q := blockDiagonalAlgebra (k := k) b V.val
  let hQ := blockDiagonalAlgebra_isHopf b V.val hΔ hUpper
  letI := hQ.hopfAlgebra
  let j := blockDiagonalQuotientMap b V.val hΔ hUpper
  let e := MulEquiv.ofBijective (hopfCharacterRestriction j)
    (blockDiagonalCharacterPullback_bijective b V.val hΔ hε hUpper hb hGen)
  obtain ⟨n, ⟨w⟩⟩ := hQBasis
  exact ⟨Q, hQ, hFlat, blockDiagonalGeneratingIndex b, l, m, d, f, e, hf, fun _ => rfl,
    hi.comp e.symm.injective, hTorus, n, ⟨w.map (MulEquiv.toAdditive e).toIntLinearEquiv⟩⟩

end

end EValuesFactorization
