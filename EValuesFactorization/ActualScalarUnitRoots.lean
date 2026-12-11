import EValuesFactorization.LocalizedUnits
import EValuesFactorization.ActualValueAlgebras

/-! Positive roots of the exponential units in the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open WideE

local notation "k" => WideE.AlgebraicComplex
local instance actualUnitRootGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

/-- Every algebraic scalar exponential has all positive roots in the
exponential coefficient ring. -/
theorem exists_exponentialAlgebra_pow_eq_of_scalarExp
    {z : ℂ} (hz : IsAlgebraicScalarExp z) (m : ℕ) (hm : 0 < m) :
    ∃ b : exponentialAlgebra, (b : ℂ) ^ m = z := by
  obtain ⟨a, β, ha, ha₀, hβ, hab⟩ := hz
  let c : k := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let δ : k := ⟨β, mem_algebraicClosure_iff.mpr hβ⟩
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hwC : (w : ℂ) ^ m = a := congrArg Subtype.val hw
  have hw₀ : (w : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow hm.ne'] at hwC
    exact ha₀ hwC.symm
  let t := δ / (m : k)
  let v : ℂ := (w : ℂ) * Complex.exp (t : ℂ)
  have hv : IsAlgebraicScalarExp v :=
    ⟨w, t, mem_algebraicClosure_iff.mp w.property, hw₀, mem_algebraicClosure_iff.mp t.property, rfl⟩
  refine ⟨⟨v, scalarExp_mem_exponentialAlgebra hv⟩, ?_⟩
  change v ^ m = z
  have ht : (m : ℂ) * (t : ℂ) = β := by
    change (m : ℂ) * ((δ : ℂ) / ((m : k) : ℂ)) = β
    rw [show ((m : k) : ℂ) = (m : ℂ) from map_natCast (algebraicClosure ℚ ℂ).val m,
      mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  change ((w : ℂ) * Complex.exp (t : ℂ)) ^ m = z
  rw [mul_pow, hwC, ← Complex.exp_nat_mul, ht, ← hab]

/-- Positive roots of units are already in the original value ring. -/
theorem exists_actualValue_pow_eq_of_scalarUnits
    {E : Subalgebra k ℂ} (hB : exponentialAlgebra ≤ E)
    (hUnits : ∀ u : Eˣ, IsAlgebraicScalarExp ((u : E) : ℂ))
    (m : ℕ) (hm : 0 < m) (u : Eˣ) : ∃ w : E, w ^ m = (u : E) := by
  obtain ⟨b, hb⟩ := exists_exponentialAlgebra_pow_eq_of_scalarExp (hUnits u) m hm
  exact ⟨Subalgebra.inclusion hB b, Subtype.ext hb⟩

end

end EValuesFactorization
