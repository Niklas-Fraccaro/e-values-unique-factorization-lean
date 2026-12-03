import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A finite enlargement of a character lattice that makes the given coroot pairings primitive. -/

noncomputable section

namespace EValuesFactorization

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The first coordinate represents a character divided by the common
denominator; the second records its integral values on the coroots. -/
abbrev CorootCharacterExtension (ν : X →ₗ[ℤ] Y) (m : ℤ) : Submodule ℤ (X × Y) :=
  LinearMap.ker (ν.comp (LinearMap.fst ℤ X Y) - m • LinearMap.snd ℤ X Y)

/-- Original characters embed without changing their coroot pairings. -/
def corootCharacterInclusion (ν : X →ₗ[ℤ] Y) (m : ℤ) :
    X →ₗ[ℤ] CorootCharacterExtension ν m :=
  ((m • (LinearMap.id : X →ₗ[ℤ] X)).prod ν).codRestrict _ (fun x => by
    change ν (m • x) - m • ν x = 0
    rw [map_smul, sub_self])

/-- A cocharacter pairing on the enlarged lattice is its second coordinate. -/
def extendedCorootPairing (ν : X →ₗ[ℤ] Y) (m : ℤ) :
    CorootCharacterExtension ν m →ₗ[ℤ] Y :=
  (LinearMap.snd ℤ X Y).comp (CorootCharacterExtension ν m).subtype

@[simp] theorem extendedCorootPairing_inclusion (ν : X →ₗ[ℤ] Y) (m : ℤ) (x : X) :
    extendedCorootPairing ν m (corootCharacterInclusion ν m x) = ν x := rfl

/-- A character upstairs with prescribed pairings exists precisely when the
corresponding multiple is a pairing vector of a downstairs character. -/
theorem mem_range_extendedCorootPairing_iff (ν : X →ₗ[ℤ] Y) (m : ℤ) (y : Y) :
    y ∈ LinearMap.range (extendedCorootPairing ν m) ↔ m • y ∈ LinearMap.range ν := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.val.1, sub_eq_zero.mp ?_⟩
    exact x.property
  · rintro ⟨x, hx⟩
    exact ⟨⟨(x, y), sub_eq_zero.mpr hx⟩, rfl⟩

theorem corootCharacterInclusion_injective [NoZeroSMulDivisors ℤ X]
    (ν : X →ₗ[ℤ] Y) {m : ℤ} (hm : m ≠ 0) : Function.Injective (corootCharacterInclusion ν m) := by
  intro x y h
  exact smul_right_injective X hm (congrArg (fun z : CorootCharacterExtension ν m => z.val.1) h)

/-- Enlarging by an integral coroot pairing condition gives a finite
character-lattice quotient. -/
theorem finite_corootCharacterExtension_quotient
    [Module.Free ℤ X] [Module.Finite ℤ X] [NoZeroSMulDivisors ℤ X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [NoZeroSMulDivisors ℤ Y]
    (ν : X →ₗ[ℤ] Y) {m : ℤ} (hm : m ≠ 0) :
    Finite (CorootCharacterExtension ν m ⧸ LinearMap.range (corootCharacterInclusion ν m)) := by
  let V := CorootCharacterExtension ν m
  let i := corootCharacterInclusion ν m
  let π := (LinearMap.fst ℤ X Y).comp V.subtype
  let b := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (X × Y)) V
  letI : Module.Free ℤ V := Module.Free.of_basis b.2
  letI : Module.Finite ℤ V := Module.Finite.of_basis b.2
  have hi : Function.Injective i := corootCharacterInclusion_injective ν hm
  have hπ : Function.Injective π := by
    intro x y hxy
    have hx : ν x.val.1 = m • x.val.2 := sub_eq_zero.mp x.property
    have hy : ν y.val.1 = m • y.val.2 := sub_eq_zero.mp y.property
    have hfst : x.val.1 = y.val.1 := hxy
    have hsnd := smul_right_injective Y hm (hx.symm.trans ((congrArg ν hfst).trans hy))
    exact Subtype.ext (Prod.ext hfst hsnd)
  apply Submodule.finiteQuotientOfFreeOfRankEq (LinearMap.range i)
  rw [← (LinearEquiv.ofInjective i hi).finrank_eq]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (LinearMap.finrank_le_finrank_of_injective hπ)

open scoped Matrix in
/-- The determinant of any nonsingular integral pairing matrix supplies a
common denominator for the primitive coroot pairings upstairs. -/
theorem extendedCorootPairing_surjective_of_pairing_det
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : X →ₗ[ℤ] (ι → ℤ)) (α : ι → X) :
    Function.Surjective (extendedCorootPairing ν (Matrix.of fun i j => ν (α j) i).det) := by
  let M : Matrix ι ι ℤ := Matrix.of fun i j => ν (α j) i
  intro y
  apply (mem_range_extendedCorootPairing_iff ν M.det y).mpr
  let c := M.adjugate *ᵥ y
  refine ⟨∑ j, c j • α j, ?_⟩
  have hVec : M *ᵥ c = M.det • y := by
    change M *ᵥ (M.adjugate *ᵥ y) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  calc
    _ = M *ᵥ c := by
      ext i
      simp [M, Matrix.mulVec, dotProduct, mul_comm]
    _ = _ := hVec

end EValuesFactorization
