import EValuesFactorization.ActualCartanIntegerPairings
import EValuesFactorization.PrimitiveWeightExtension

/-! The integer pairing and its finite primitive enlargement for a literal Cartan. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {W ι : Type*}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup W] [NoZeroSMulDivisors ℤ W] [Fintype ι] [DecidableEq ι]

local notation "g" => hopfInvariantDerivations k H
local notation "Φ" => LieAlgebra.IsKilling.rootSystem

set_option maxHeartbeats 200000 in
/-- The literal torus differential gives the positive simple-coroot pairings
on its character lattice. A finite enlargement has prescribed integral
pairings with all simple coroots. -/
theorem exists_actualCartanCoverLattice
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (S : LieIdeal k g) [IsKilling k S] [FiniteDimensional k S]
    (C : LieSubalgebra k S) [C.IsCartanSubalgebra] [IsTriangularizable k C S]
    (b : (Φ C).Base) (d : ι → W)
    (π : H →ₐc[k] diagonalWeightAlgebra k d)
    (hπ : ∀ i j, π (U.val i j) = if i = j then diagonalWeightMonomial k d i else 0)
    (hLift : ∀ z : C, ∃ v : hopfInvariantDerivations k (diagonalWeightAlgebra k d),
      hopfInvariantDerivationsMap π v = S.incl z) :
    ∃ (ν : b.support → diagonalCharacterLattice d →+ ℤ) (m : ℤ),
      m ≠ 0 ∧
      (∀ i j, (ν i (diagonalCharacter d j) : k) =
        hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) j j) ∧
      IsPrimitiveCorootExtension ν m := by
  have pairings : ∃ ν : b.support → diagonalCharacterLattice d →+ ℤ, ∀ i,
      hopfLieMatrix U.val (S.incl ((Φ C).coroot i.val : C)) =
        Matrix.diagonal (fun l => (ν i (diagonalCharacter d l) : k)) :=
    exists_literalCartanIntegerPairings
      (k := k) (H := H) (W := W) (ι := ι) U hΔ hε hGen S C b d π hπ hLift
  let ν : b.support → diagonalCharacterLattice d →+ ℤ := pairings.choose
  let ρ : S →ₗ⁅k⁆ Matrix ι ι k := (hopfLieMatrixHom U.val hΔ).comp S.incl
  have hρ : Injective ρ := (hopfLieMatrixHom_injective U.val hΔ hGen).comp Subtype.val_injective
  have hνρ (i : b.support) : ρ ((Φ C).coroot i.val : C).val =
      Matrix.diagonal (fun l => (ν i (diagonalCharacter d l) : k)) := pairings.choose_spec i
  refine ⟨ν, ?_⟩
  exact exists_primitiveExtension_of_integerWeights
    (k := k) (W := W) (ι := ι) (L := S) (C := C) ρ hρ b d ν hνρ

end

end EValuesFactorization
