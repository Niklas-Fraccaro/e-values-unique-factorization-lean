import EValuesFactorization.TorusCharacterLattice
import WideE.DiagonalDerivationTorus

/-! Torsion-free character groups preserve faithfulness upon passage to an identity component. -/

namespace EValuesFactorization

noncomputable section

open WideE

variable {k H A C : Type*} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing C] [HopfAlgebra k C]

local notation "Γ[" V "]" => normalizedGrouplikeUnits (k := k) (H := V)

theorem hopfCharacterRestriction_comp (f : H →ₐc[k] A) (g : A →ₐc[k] C) :
    hopfCharacterRestriction (g.comp f) = (hopfCharacterRestriction g).comp (hopfCharacterRestriction f) :=
  MonoidHom.ext fun _ => Subtype.ext (Units.ext rfl)

theorem hopfCharacterRestriction_injective (f : H →ₐc[k] A) (hf : Function.Injective f) :
    Function.Injective (hopfCharacterRestriction f) := by
  intro u v huv
  exact Subtype.ext (Units.ext (hf (congrArg (fun w : Γ[A] => (w.val : A)) huv)))

/-- A character of a finite-type Hopf domain in characteristic zero has no
nontrivial finite order. -/
theorem character_eq_one_of_positive_power_eq_one [CharZero k] [IsDomain H]
    [Algebra.FiniteType k H] (u : Γ[H]) (n : ℕ) (hn : n ≠ 0) (hu : u ^ n = 1) : u = 1 := by
  letI : CharZero H := Algebra.charZero_of_charZero k H
  have hPower : (u.val : H) ^ n = 1 := congrArg (fun w : Γ[H] => (w.val : H)) hu
  apply character_eq_one_of_differential_eq_zero k u
  ext D
  have hD : D.val ((u.val : H) ^ n) = 0 := by rw [hPower, D.val.map_one_eq_zero]
  rw [D.val.leibniz_pow] at hD
  change n • ((u.val : H) ^ (n - 1) * D.val (u.val : H)) = 0 at hD
  rw [nsmul_eq_mul, ← mul_assoc] at hD
  have hp : (n : H) * (u.val : H) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ u.val.ne_zero)
  have hDz := (mul_eq_zero.mp hD).resolve_left hp
  change Bialgebra.counitAlgHom k H (D.val (u.val : H)) = 0
  rw [hDz, map_zero]

/-- A split torus has a torsion-free character group. -/
theorem splitTorusCharacter_eq_one_of_positive_power_eq_one [CharZero k] {ι τ : Type*}
    (d : ι → τ → k) (u : Γ[diagonalWeightAlgebra k d]) (n : ℕ) (hn : n ≠ 0)
    (hu : u ^ n = 1) : u = 1 := by
  let e := (splitTorusCharacterGroupEquiv k (Λ := Multiplicative (diagonalCharacterLattice d))).symm
  apply e.injective
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext t
  have h := congrArg e hu
  rw [map_pow, map_one] at h
  have ht := congrArg (fun w : Multiplicative (diagonalCharacterLattice d) =>
    (w.toAdd.val : τ → k) t) h
  change n • (e u).toAdd.val t = 0 at ht
  rw [nsmul_eq_mul] at ht
  change (e u).toAdd.val t = (e 1).toAdd.val t
  rw [map_one]
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- Character detection survives another restriction with a finite-exponent
kernel when every finite-order source character is trivial. -/
theorem hopfCharacterRestriction_comp_injective_of_kernel_exponent
    (f : H →ₐc[k] A) (g : A →ₐc[k] C)
    (hf : Function.Injective (hopfCharacterRestriction f))
    (hTorsion : ∀ (u : Γ[H]) (n : ℕ), n ≠ 0 → u ^ n = 1 → u = 1)
    (n : ℕ) (hn : n ≠ 0)
    (hKernel : ∀ v : Γ[A], hopfCharacterRestriction g v = 1 → v ^ n = 1) :
    Function.Injective (hopfCharacterRestriction (g.comp f)) := by
  apply (injective_iff_map_eq_one (hopfCharacterRestriction (g.comp f))).mpr
  intro u hu
  have h := hKernel (hopfCharacterRestriction f u) (by
    simpa only [hopfCharacterRestriction_comp, MonoidHom.comp_apply] using hu)
  have hPower : hopfCharacterRestriction f (u ^ n) = 1 := by rw [map_pow, h]
  exact hTorsion u n hn ((injective_iff_map_eq_one (hopfCharacterRestriction f)).mp hf _ hPower)

end

end EValuesFactorization
