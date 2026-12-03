import EValuesFactorization.CorootCharacterExtension
import EValuesFactorization.RootCorootPairingDeterminant

/-! The simple roots supply a finite character enlargement with primitive coroots. -/

noncomputable section

namespace EValuesFactorization

open RootPairing

variable {k ι M N X : Type*} [Field k] [CharZero k] [Finite ι] [DecidableEq ι]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [NoZeroSMulDivisors ℤ X]
  {P : RootSystem ι k M N}

local instance (b : P.Base) : Fintype b.support := Fintype.ofFinite _

/-- In the finite enlarged lattice every integral vector of simple-coroot
pairings occurs, in particular the vectors of the fundamental weights. -/
theorem exists_primitiveCorootCharacterExtension (b : P.Base)
    (ν : X →ₗ[ℤ] (b.support → ℤ)) (α : b.support → X)
    (hν : ∀ i j, (ν (α j) i : k) = P.pairing j i) :
    ∃ m : ℤ, m ≠ 0 ∧
      Finite (CorootCharacterExtension ν m ⧸ LinearMap.range (corootCharacterInclusion ν m)) ∧
      Function.Surjective (extendedCorootPairing ν m) := by
  letI : Fintype ι := Fintype.ofFinite ι
  let M₀ : Matrix b.support b.support ℤ := Matrix.of fun i j => ν (α j) i
  have hM : M₀.map (Int.castRingHom k) = Matrix.of (fun (i j : b.support) => P.pairing j i) :=
    Matrix.ext hν
  have hDet : M₀.det ≠ 0 := by
    intro h
    apply rootCorootPairing_det_ne_zero b
    rw [← hM]
    change ((Int.castRingHom k).mapMatrix M₀).det = 0
    rw [← RingHom.map_det, h, map_zero]
  exact ⟨M₀.det, hDet, finite_corootCharacterExtension_quotient ν hDet,
    extendedCorootPairing_surjective_of_pairing_det ν α⟩

end EValuesFactorization
