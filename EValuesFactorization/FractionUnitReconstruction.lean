import EValuesFactorization.FractionDivisorLimit
import EValuesFactorization.Ramification

/-! Recovering the integral units from the abstract fraction field using its divisor coordinates. -/

namespace EValuesFactorization

/-- If the fraction-unit quotient is free abelian and the integral units are divisible,
the units in the image of the ring are exactly the elements in every positive power image. -/
theorem fractionUnit_mem_integral_image_iff_all_positive_powers {R F J : Type*}
    [CommRing R] [Field F] [Algebra R F]
    (e : FractionUnitQuotient R F ≃+ (J →₀ ℤ))
    (roots : ∀ n : ℕ, 0 < n → Function.Surjective (fun v : Rˣ => v ^ n)) (x : Fˣ) :
    x ∈ Set.range (Units.map (algebraMap R F).toMonoidHom) ↔
      ∀ n : ℕ, 0 < n → ∃ y : Fˣ, y ^ n = x := by
  constructor
  · rintro ⟨u, rfl⟩ n hn
    obtain ⟨v, hv⟩ := roots n hn u
    change v ^ n = u at hv
    exact ⟨Units.map (algebraMap R F).toMonoidHom v, by rw [← map_pow, hv]⟩
  · intro hx
    let p : Additive Fˣ →+ FractionUnitQuotient R F := QuotientAddGroup.mk' (integralUnitSubgroup R F)
    let q := e.toAddMonoidHom.comp p
    have hq : q (Additive.ofMul x) = 0 := by
      ext i
      let a : (J →₀ ℤ) →+ ℤ := (Finsupp.lapply i : (J →₀ ℤ) →ₗ[ℤ] ℤ).toAddMonoidHom
      let v : Fˣ →* Multiplicative ℤ := (a.comp q).toMultiplicative
      have h := integer_value_eq_one_of_all_positive_powers v hx
      exact congrArg Multiplicative.toAdd h
    have hp : p (Additive.ofMul x) = 0 := e.injective (hq.trans (map_zero e).symm)
    obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff _).mp hp)
    exact ⟨u.toMul, congrArg Additive.toMul hu⟩

end EValuesFactorization
