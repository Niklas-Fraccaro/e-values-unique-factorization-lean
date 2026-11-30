import EValuesFactorization.Values
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Positive roots in the unit groups classified by scalar exponentials. -/

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex

/-- Unit classification by scalar exponentials gives the divisibility input
for the intrinsic unit-group formula in §12. -/
theorem unit_power_surjective_of_exponential_units (R : Subring ℂ)
    (hexp : exponentialAlgebra.toSubring ≤ R)
    (classify : ∀ x : R, IsUnit x ↔ WideE.IsAlgebraicScalarExp (x : ℂ))
    (n : ℕ) (hn : 0 < n) : Function.Surjective (fun u : Rˣ => u ^ n) := by
  intro u
  obtain ⟨c, a, hc, hc₀, ha, hu⟩ := (classify (u : R)).mp u.isUnit
  let α : k := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let β : k := α / n
  let c' : k := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c' hn
  have hcroot : (z : ℂ) ^ n = c := by
    exact (map_pow (algebraMap k ℂ) z n).symm.trans
      (congrArg (algebraMap k ℂ) hz)
  have hz₀ : (z : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hcroot
    exact hc₀ hcroot.symm
  have hab : (n : ℂ) * (β : ℂ) = a := by
    change (n : ℂ) * algebraMap k ℂ (α / n) = a
    rw [map_div₀, map_natCast, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
    rfl
  let t : ℂ := (z : ℂ) * Complex.exp (β : ℂ)
  have ht : WideE.IsAlgebraicScalarExp t :=
    ⟨z, β, mem_algebraicClosure_iff.mp z.property, hz₀,
      mem_algebraicClosure_iff.mp β.property, rfl⟩
  let tR : R := ⟨t, hexp (scalarExp_mem_exponentialAlgebra ht)⟩
  obtain ⟨v, hv⟩ := (classify tR).mpr ht
  refine ⟨v, Units.ext (Subtype.ext ?_)⟩
  change ((v : R) : ℂ) ^ n = ((u : R) : ℂ)
  rw [show ((v : R) : ℂ) = t from congrArg Subtype.val hv, hu]
  change ((z : ℂ) * Complex.exp (β : ℂ)) ^ n = c * Complex.exp a
  rw [mul_pow, hcroot, ← Complex.exp_nat_mul, hab]

end EValuesFactorization
