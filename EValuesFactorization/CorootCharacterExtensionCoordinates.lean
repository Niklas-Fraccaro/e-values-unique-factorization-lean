import EValuesFactorization.CorootCharacterExtension
import Mathlib.RingTheory.FiniteType

/-! The enlarged character lattice has finite free coordinates. -/

noncomputable section

namespace EValuesFactorization

variable {X Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- In the ambient direct sum of the two integer lattices, the linear
equations defining the enlargement cut out a finite free submodule. -/
def corootCharacterExtensionBasis (ν : X →ₗ[ℤ] Y) (m : ℤ) :
    Σ r : ℕ, Basis (Fin r) ℤ (CorootCharacterExtension ν m) :=
  Submodule.basisOfPid (Module.Free.chooseBasis ℤ (X × Y)) (CorootCharacterExtension ν m)

/-- The enlarged split torus has a finite type coordinate ring. -/
theorem finiteType_corootCharacterExtensionTorus {k : Type*} [Field k]
    (ν : X →ₗ[ℤ] Y) (m : ℤ) :
    Algebra.FiniteType k (AddMonoidAlgebra k (CorootCharacterExtension ν m)) := by
  letI : Module.Finite ℤ (CorootCharacterExtension ν m) :=
    Module.Finite.of_basis (corootCharacterExtensionBasis ν m).2
  exact AddMonoidAlgebra.finiteType_iff_group_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)

section Pairing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate the enlarged character on one chosen simple coroot. -/
def extendedCorootPairingCoordinate (ν : X →ₗ[ℤ] (ι → ℤ)) (m : ℤ) (i : ι) :
    CorootCharacterExtension ν m →+ ℤ :=
  ((LinearMap.proj i).comp (extendedCorootPairing ν m)).toAddMonoidHom

@[simp]
theorem extendedCorootPairingCoordinate_inclusion
    (ν : X →ₗ[ℤ] (ι → ℤ)) (m : ℤ) (i : ι) (x : X) :
    extendedCorootPairingCoordinate ν m i (corootCharacterInclusion ν m x) = ν x i := rfl

/-- The unit coordinate vectors give characters with the primitive simple
coroot pairings needed by the literal boundary divisors. -/
theorem exists_primitive_extendedCorootCharacters
    (ν : X →ₗ[ℤ] (ι → ℤ)) (m : ℤ)
    (h : Function.Surjective (extendedCorootPairing ν m)) :
    ∃ χ : ι → CorootCharacterExtension ν m,
      (∀ i, extendedCorootPairingCoordinate ν m i (χ i) = 1) ∧
      ∀ i j, i ≠ j → extendedCorootPairingCoordinate ν m j (χ i) = 0 := by
  choose χ hχ using fun i : ι => h (Pi.single i (1 : ℤ))
  refine ⟨χ, ?_, ?_⟩
  · intro i
    exact (congrFun (hχ i) i).trans (Pi.single_eq_same i _)
  · intro i j hij
    exact (congrFun (hχ i) j).trans (Pi.single_eq_of_ne hij.symm _)

end Pairing

end EValuesFactorization
