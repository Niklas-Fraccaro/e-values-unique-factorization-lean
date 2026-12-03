import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Group

/-! A highest-weight coefficient is nonzero on precisely the Weyl representatives fixing its weight. -/

namespace EValuesFactorization

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

local notation "End" => Module.End k V

/-- A weight-line coefficient detects whether a normalizer element preserves
its character. This is the nonvanishing criterion on a Bruhat representative. -/
theorem coefficient_ne_zero_iff_weyl_fixes_weight
    (ρ : G →* Endˣ) (T : Subgroup G) (χ : T →* kˣ)
    (w : G) (A : T ≃* T) (hA : ∀ t : T, (A t : G) = w * (t : G) * w⁻¹)
    (v : V) (ℓ : V →ₗ[k] k) (hℓ : ℓ v ≠ 0)
    (hv : ∀ t : T, (ρ (t : G)).val v = (↑(χ t) : k) • v)
    (hDual : ∀ (t : T) (u : V), ℓ ((ρ (t : G)).val u) = (↑(χ t) : k) * ℓ u)
    (hLine : ∀ u : V, (∀ t : T, (ρ (t : G)).val u = (↑(χ t) : k) • u) → ∃ a : k, u = a • v) :
    ℓ ((ρ w).val v) ≠ 0 ↔ ∀ t : T, χ (A.symm t) = χ t := by
  let u := (ρ w).val v
  have hMul (p q : G) (x : V) : (ρ (p * q)).val x = (ρ p).val ((ρ q).val x) := by
    rw [map_mul, Units.val_mul, Module.End.mul_apply]
  have hWeight (t : T) : (ρ (t : G)).val u = (↑(χ (A.symm t)) : k) • u := by
    have hRel : (t : G) = w * (A.symm t : G) * w⁻¹ := by
      simpa only [A.apply_symm_apply] using hA (A.symm t)
    have ht : (t : G) * w = w * (A.symm t : G) := by
      calc
        _ = (w * (A.symm t : G) * w⁻¹) * w := congrArg (· * w) hRel
        _ = _ := by group
    change (ρ (t : G)).val ((ρ w).val v) = _
    rw [← hMul, ht, hMul, hv, map_smul]
  change ℓ u ≠ 0 ↔ _
  constructor
  · intro hn t
    apply Units.ext
    have h := congrArg ℓ (hWeight t)
    rw [hDual, map_smul, smul_eq_mul] at h
    exact mul_right_cancel₀ hn h.symm
  · intro hFix
    obtain ⟨a, ha⟩ := hLine u fun t => by simpa only [hFix t] using hWeight t
    have hv₀ : v ≠ 0 := fun h => hℓ (by rw [h, map_zero])
    have hu₀ : u ≠ 0 := by
      intro h
      have he := hMul w⁻¹ w v
      rw [inv_mul_cancel, map_one, Units.val_one, Module.End.one_apply] at he
      rw [show (ρ w).val v = 0 from h, map_zero] at he
      exact hv₀ he
    have ha₀ : a ≠ 0 := fun h => hu₀ (by rw [ha, h, zero_smul])
    rw [ha, map_smul, smul_eq_mul]
    exact mul_ne_zero ha₀ hℓ

end EValuesFactorization
