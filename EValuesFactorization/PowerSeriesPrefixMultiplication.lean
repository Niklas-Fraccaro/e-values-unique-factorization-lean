import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-! Multiply coefficient prefix clearings through formal power-series convolutions. -/

noncomputable section

open Finset
open scoped PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- Two prefix multipliers clear their power-series product with the product
of the same multipliers. -/
theorem isIntegral_coeff_powerSeries_mul_of_prefix
    (f g : K⟦X⟧) (c d : K) (N : ℕ)
    (hf : ∀ m ≤ N, IsIntegral ℤ (c * PowerSeries.coeff K m f))
    (hg : ∀ m ≤ N, IsIntegral ℤ (d * PowerSeries.coeff K m g)) :
    ∀ m ≤ N, IsIntegral ℤ ((c * d) * PowerSeries.coeff K m (f * g)) := by
  intro m hm
  rw [PowerSeries.coeff_mul, mul_sum]
  apply IsIntegral.sum
  intro k hk
  have hIndex := mem_antidiagonal.mp hk
  have hk₁ : k.1 ≤ N := by omega
  have hk₂ : k.2 ≤ N := by omega
  convert (hf _ hk₁).mul (hg _ hk₂) using 1
  ring

end EValuesFactorization
