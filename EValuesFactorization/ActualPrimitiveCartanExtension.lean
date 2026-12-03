import EValuesFactorization.CartanRootCharacter
import EValuesFactorization.PrimitiveCorootCharacterLattice
import Mathlib.Algebra.Lie.Weights.RootSystem

/-! Simple-root matrices supply primitive weights in the finite enlargement of the actual Cartan. -/

noncomputable section

namespace EValuesFactorization

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix

variable {k L ι W : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι] [AddCommGroup W]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C

/-- The literal integer pairings selected in a diagonal faithful
representation have full rank, since each simple root is a difference of two
actual matrix weights. The corresponding finite enlarged lattice has all
fundamental coroot pairing vectors. -/
theorem exists_actualPrimitiveCartanExtension
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hρ : Injective ρ)
    (b : (Φ).Base) (d : ι → W)
    [Module.Free ℤ (diagonalCharacterLattice d)] [Module.Finite ℤ (diagonalCharacterLattice d)]
    [NoZeroSMulDivisors ℤ (diagonalCharacterLattice d)]
    (q : C → W →+ k)
    (hDiag : ∀ z : C, ρ z.val = Matrix.diagonal (fun i => q z (d i)))
    (ν : b.support → diagonalCharacterLattice d →+ ℤ)
    (hν : ∀ i j, (ν i (diagonalCharacter d j) : k) = ρ ((Φ).coroot i.val : C).val j j) :
    let pairs : diagonalCharacterLattice d →ₗ[ℤ] (b.support → ℤ) :=
      (show diagonalCharacterLattice d →+ (b.support → ℤ) from
        { toFun := fun a i => ν i a
          map_zero' := funext fun i => (ν i).map_zero
          map_add' := fun a b => funext fun i => (ν i).map_add a b }).toIntLinearMap
    ∃ m : ℤ, m ≠ 0 ∧
      Finite (CorootCharacterExtension pairs m ⧸ LinearMap.range (corootCharacterInclusion pairs m)) ∧
      Function.Surjective (extendedCorootPairing pairs m) := by
  intro pairs
  classical
  have hr (j : b.support) : ∃ i₀ i₁ : ι, ∀ z : C, q z (d i₀ - d i₁) = (Φ).root j.val z := by
    let i := j.val
    let α : Weight k C L := i.val
    have hα : α.IsNonZero := (Finset.mem_filter.mp i.property).2
    obtain ⟨h, e, f, hTriple, he, _⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    exact exists_diagonalWeightDifference_of_rootDirection ρ C d q hDiag _ e
      (fun he₀ => hTriple.e_ne_zero (hρ (he₀.trans ρ.toLinearMap.map_zero.symm)))
      (lie_eq_smul_of_mem_rootSpace he)
  choose i₀ i₁ hRoot using hr
  let α (j : b.support) := diagonalCharacter d (i₀ j) - diagonalCharacter d (i₁ j)
  have hPair (i j : b.support) : (pairs (α j) i : k) = (Φ).pairing j.val i.val := by
    let J := (Φ).coroot i.val
    have hv (l : ι) : (ν i (diagonalCharacter d l) : k) = q J (d l) := by
      rw [hν, hDiag, Matrix.diagonal_apply_eq]
    change (↑(ν i (diagonalCharacter d (i₀ j) - diagonalCharacter d (i₁ j))) : k) = _
    rw [map_sub, Int.cast_sub, hv, hv, ← map_sub, hRoot]
    rfl
  exact exists_primitiveCorootCharacterExtension b pairs α hPair

end EValuesFactorization
