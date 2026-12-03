import EValuesFactorization.CoverRegularAction

/-! The period of a deck point is the period of its regular coordinate pullback. -/

namespace EValuesFactorization

universe u

variable {k H : Type u} {C : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Group C]

theorem coverGroupActionIterate_deckPullback
    (θ : C → H →ₐc[k] H) (hOne : θ 1 = BialgHom.id k H)
    (hMul : ∀ a b, θ (a * b) = (θ b).comp (θ a)) (c : C) (n : ℕ) :
    coverGroupActionIterate (θ c) n = θ (c ^ n) := by
  induction n with
  | zero => simpa [coverGroupActionIterate] using hOne.symm
  | succ n ih =>
    change (coverGroupActionIterate (θ c) n).comp (θ c) = θ (c ^ (n + 1))
    rw [ih, pow_succ', hMul]

theorem coverGroupActionIterate_inverseDeckPullback_period
    (θ : C → H →ₐc[k] H) (hOne : θ 1 = BialgHom.id k H)
    (hMul : ∀ a b, θ (a * b) = (θ b).comp (θ a)) {c : C} {n : ℕ} (h : c ^ n = 1) :
    coverGroupActionIterate (θ c⁻¹) n = BialgHom.id k H := by
  rw [coverGroupActionIterate_deckPullback θ hOne hMul, inv_pow, h, inv_one, hOne]

end EValuesFactorization
