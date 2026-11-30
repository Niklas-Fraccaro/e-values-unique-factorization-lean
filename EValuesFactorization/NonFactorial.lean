import EValuesFactorization.Units
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The arbitrarily refinable factorization of e−1 from §1. -/

noncomputable section

namespace EValuesFactorization

local notation "k" => WideE.AlgebraicComplex
local instance nonFactorialExponentialAlgebra : Algebra k exponentialAlgebra :=
  exponentialAlgebra.algebra

private def dyadic (n : ℕ) : k := (1 / 2 : k) ^ n

private theorem dyadic_ne_zero (n : ℕ) : dyadic n ≠ 0 := by
  unfold dyadic
  exact pow_ne_zero _ (by norm_num)

private theorem dyadic_succ_add (n : ℕ) : dyadic (n + 1) + dyadic (n + 1) = dyadic n := by
  simp only [dyadic, pow_succ]
  rw [← mul_add, show (1 / 2 : k) + 1 / 2 = 1 by norm_num, mul_one]

private theorem exponentialValue_add (x y : k) :
    exponentialValue (x + y) = exponentialValue x * exponentialValue y :=
  Subtype.ext (Complex.exp_add _ _)

/-- The exponential factor e−1 gives an infinite strictly descending divisor sequence
in any value ring whose inclusion preserves nonunits of the exponential subring. -/
theorem not_uniqueFactorizationMonoid_of_exponential_inclusion
    {R : Type*} [CommRing R] [IsDomain R]
    (f : exponentialAlgebra →+* R) (inj : Function.Injective f)
    (unit_reflects : ∀ x, IsUnit (f x) → IsUnit x)
    (hindep : ExponentialIndependence) :
    ¬ UniqueFactorizationMonoid R := by
  intro hUFD
  letI : UniqueFactorizationMonoid R := hUFD
  let x (n : ℕ) : R := f (exponentialValue (dyadic n) - 1)
  have hx (n : ℕ) : x n ≠ 0 := by
    intro hz
    have hb := inj (hz.trans (map_zero f).symm)
    have hexp : Complex.exp (dyadic n : ℂ) = Complex.exp ((0 : k) : ℂ) := by
      have hcoe := congrArg (fun u : exponentialAlgebra => (u : ℂ)) hb
      simpa using sub_eq_zero.mp (show Complex.exp (dyadic n : ℂ) - 1 = 0 from hcoe)
    exact dyadic_ne_zero n (hindep.injective hexp)
  have hstep (n : ℕ) : DvdNotUnit (x (n + 1)) (x n) := by
    refine ⟨hx _, f (exponentialValue (dyadic (n + 1)) + 1), ?_, ?_⟩
    · intro h
      apply not_isUnit_exponentialValue_sub_scalar hindep (dyadic_ne_zero (n + 1))
        (neg_ne_zero.mpr one_ne_zero : (-1 : k) ≠ 0)
      simpa [sub_neg_eq_add] using unit_reflects _ h
    · change f (exponentialValue (dyadic n) - 1) =
        f (exponentialValue (dyadic (n + 1)) - 1) *
          f (exponentialValue (dyadic (n + 1)) + 1)
      rw [← map_mul, ← dyadic_succ_add, exponentialValue_add]
      congr 1
      ring
  exact (WellFounded.wellFounded_iff_no_descending_seq.mp wellFounded_dvdNotUnit).false
    ⟨x, hstep⟩

theorem strict_not_uniqueFactorizationMonoid :
    ¬ UniqueFactorizationMonoid StrictEUnit.strictEValueSubring :=
  not_uniqueFactorizationMonoid_of_exponential_inclusion exponentialToStrict
    exponentialToStrict_injective (fun x => (isUnit_exponentialToStrict_iff x).mp)
    exponentialIndependence

theorem wide_not_uniqueFactorizationMonoid :
    ¬ UniqueFactorizationMonoid WideE.valueSubring :=
  not_uniqueFactorizationMonoid_of_exponential_inclusion exponentialToWide
    exponentialToWide_injective (fun x => (isUnit_exponentialToWide_iff x).mp)
    exponentialIndependence

end EValuesFactorization
