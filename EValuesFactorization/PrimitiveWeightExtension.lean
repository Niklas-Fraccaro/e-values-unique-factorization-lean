import EValuesFactorization.CartanRootCharacter
import EValuesFactorization.PrimitiveCorootCharacterLattice
import Mathlib.Algebra.Lie.Weights.RootSystem

/-! The integer weights of the simple roots determine the finite primitive enlargement. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix

variable {k W ι : Type*} [Field k] [CharZero k]
  [AddCommGroup W] [NoZeroSMulDivisors ℤ W] [Fintype ι] [DecidableEq ι]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem

/-- Collect the integer pairings with the simple coroots into one lattice map. -/
def simpleCorootPairingMap {Λ I : Type*} [AddCommGroup Λ] (ν : I → Λ →+ ℤ) :
    Λ →ₗ[ℤ] (I → ℤ) :=
  (show Λ →+ (I → ℤ) from
    { toFun := fun a i => ν i a
      map_zero' := funext fun i => (ν i).map_zero
      map_add' := fun a b => funext fun i => (ν i).map_add a b }).toIntLinearMap

/-- The enlarged lattice has finite index and every integral coroot pairing occurs. -/
structure IsPrimitiveCorootExtension {Λ I : Type*} [AddCommGroup Λ]
    (ν : I → Λ →+ ℤ) (m : ℤ) : Prop where
  finiteIndex : Finite (CorootCharacterExtension (simpleCorootPairingMap ν) m ⧸
    LinearMap.range (corootCharacterInclusion (simpleCorootPairingMap ν) m))
  pairing_surjective : Surjective (extendedCorootPairing (simpleCorootPairingMap ν) m)

omit [NoZeroSMulDivisors ℤ W] in
set_option maxHeartbeats 200000 in
private theorem exists_simpleRootCharacters_of_integerWeights {L : Type*}
    [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
    {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hρ : Injective ρ) (b : (Φ C).Base) (d : ι → W)
    (ν : b.support → diagonalCharacterLattice d →+ ℤ)
    (hw : ∀ i, ρ ((Φ C).coroot i.val : C).val =
      Matrix.diagonal (fun l => (ν i (diagonalCharacter d l) : k))) :
    ∃ α : b.support → diagonalCharacterLattice d,
      ∀ i j, (simpleCorootPairingMap ν (α j) i : k) = (Φ C).pairing j.val i.val := by
  have hRoot (j : b.support) : ∃ a : diagonalCharacterLattice d,
      ∀ i, ((ν i) a : k) = (Φ C).pairing j.val i.val := by
    let α : Weight k C L := j.val.val
    have hα : α.IsNonZero := (Finset.mem_filter.mp j.val.property).2
    obtain ⟨_, e, _, ht, he, _⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    have hX : ρ e ≠ 0 := fun h => ht.e_ne_zero (hρ (h.trans ρ.map_zero.symm))
    have hEntry : ∃ l r, ρ e l r ≠ 0 := by
      by_contra! h
      exact hX (Matrix.ext h)
    obtain ⟨l, r, hr⟩ := hEntry
    refine ⟨diagonalCharacter d l - diagonalCharacter d r, fun i => ?_⟩
    let J := (Φ C).coroot i.val
    let q := (Int.castAddHom k).comp (ν i)
    have hBracket : ⁅J.val, e⁆ = (Φ C).root j.val J • e := lie_eq_smul_of_mem_rootSpace he J
    have hLie : ⁅Matrix.diagonal (fun a => q (diagonalCharacter d a)), ρ e⁆ =
        (Φ C).root j.val J • ρ e :=
      (congrArg (fun M : Matrix ι ι k => ⁅M, ρ e⁆) (hw i)).symm.trans
        ((ρ.map_lie J.val e).symm.trans
          ((congrArg ρ hBracket).trans (ρ.toLinearMap.map_smul _ e)))
    exact diagonalWeightDifference_apply_of_bracket_entry (diagonalCharacter d) q
      (ρ e) _ hLie l r hr
  choose α hα using hRoot
  exact ⟨α, fun i j => hα j i⟩

set_option maxHeartbeats 320000 in
/-- Integral diagonal coroot weights give a finite lattice with primitive pairings. -/
theorem exists_primitiveExtension_of_integerWeights {L : Type*}
    [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
    {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hρ : Injective ρ) (b : (Φ C).Base) (d : ι → W)
    (ν : b.support → diagonalCharacterLattice d →+ ℤ)
    (hν : ∀ i, ρ ((Φ C).coroot i.val : C).val =
      Matrix.diagonal (fun l => (ν i (diagonalCharacter d l) : k))) :
    ∃ m : ℤ,
      m ≠ 0 ∧
      (∀ i j, (ν i (diagonalCharacter d j) : k) = ρ ((Φ C).coroot i.val : C).val j j) ∧
      IsPrimitiveCorootExtension ν m := by
  classical
  obtain ⟨α, hα⟩ := exists_simpleRootCharacters_of_integerWeights ρ hρ b d ν hν
  obtain ⟨_, ⟨B⟩⟩ := diagonalWeightLattice_exists_basis d
  letI : Module.Free ℤ (diagonalCharacterLattice d) := Module.Free.of_basis B
  letI : Module.Finite ℤ (diagonalCharacterLattice d) := Module.Finite.of_basis B
  obtain ⟨m, hm, hFin, hSurj⟩ := exists_primitiveCorootCharacterExtension b (simpleCorootPairingMap ν) α hα
  refine ⟨m, hm, (fun i j => ?_), ⟨hFin, hSurj⟩⟩
  exact ((congrArg (fun M : Matrix ι ι k => M j j) (hν i)).trans
    (Matrix.diagonal_apply_eq (fun l => (ν i (diagonalCharacter d l) : k)) j)).symm

end

end EValuesFactorization
