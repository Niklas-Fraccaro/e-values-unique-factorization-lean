import Mathlib.RingTheory.TensorProduct.Basic

/-! Equivariant inclusions respect a fixed square of the coordinate maps. -/

noncomputable section

namespace EValuesFactorization

open scoped TensorProduct

variable {k S₀ S A₀ A H₀ H J : Type*}
  [CommRing k] [CommRing S₀] [CommRing S] [CommRing A₀] [CommRing A]
  [CommRing H₀] [CommRing H] [CommRing J]
  [Algebra k S₀] [Algebra k S] [Algebra k A₀] [Algebra k A]
  [Algebra k H₀] [Algebra k H] [Algebra k J]

/-- In a commuting square of equivariant maps, the top quotient restricted
to the image of the original torsor agrees with the prescribed quotient. -/
theorem coverCoaction_on_original_of_square
    (ρ₀ : S₀ → S₀ ⊗[k] H₀) (ρ : S → S ⊗[k] H)
    (σ₀ : A₀ → A₀ ⊗[k] J) (σ : A → A ⊗[k] J)
    (j : S₀ →ₐ[k] A₀) (i : S₀ →ₐ[k] S) (inc : A₀ →ₐ[k] A) (f : S →ₐ[k] A)
    (e : H₀ →ₐ[k] H) (π₀ : H₀ →ₐ[k] J) (π : H →ₐ[k] J)
    (hSquare : f.comp i = inc.comp j) (hComp : π.comp e = π₀)
    (hOld : ∀ s, ρ (i s) = Algebra.TensorProduct.map i e (ρ₀ s))
    (hInc : ∀ a, σ (inc a) = Algebra.TensorProduct.map inc (AlgHom.id k J) (σ₀ a))
    (hPrescribed : ∀ s, σ₀ (j s) = Algebra.TensorProduct.map j π₀ (ρ₀ s))
    (x : S₀) : σ (f (i x)) = Algebra.TensorProduct.map f π (ρ (i x)) := by
  have hx : f (i x) = inc (j x) := DFunLike.congr_fun hSquare x
  rw [hx, hInc, hPrescribed, hOld]
  change ((Algebra.TensorProduct.map inc (AlgHom.id k J)).comp (Algebra.TensorProduct.map j π₀)) (ρ₀ x) =
    ((Algebra.TensorProduct.map f π).comp (Algebra.TensorProduct.map i e)) (ρ₀ x)
  rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hSquare, hComp, AlgHom.id_comp]

end EValuesFactorization
