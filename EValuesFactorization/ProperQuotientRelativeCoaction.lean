import WideE.GaloisTorsor

/-! Restrict a commuting square of absolute coactions to the prescribed
relative groups. -/

namespace EValuesFactorization

open scoped TensorProduct

variable {k A P J G D H : Type*} [CommRing k]
  [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [CommRing J] [Algebra k J] [CommRing G] [Algebra k G]
  [CommRing D] [Algebra k D] [CommRing H] [Algebra k H]

/-- The same map of quotient algebras commutes with the relative
coactions whenever the two marked coordinate restrictions agree. -/
theorem relativeCoaction_of_absoluteQuotientSquare
    (a : A →ₐ[k] P) (f : J →ₐ[k] G)
    (r : G →ₐ[k] H) (π : J →ₐ[k] D) (i : D →ₐ[k] H)
    (hGroup : r.comp f = i.comp π)
    (ρ : A →ₐ[k] A ⊗[k] J) (σ : P →ₐ[k] P ⊗[k] G)
    (ρ₀ : A →ₐ[k] A ⊗[k] D) (σ₀ : P →ₐ[k] P ⊗[k] H)
    (h : ∀ x, σ (a x) = Algebra.TensorProduct.map a f (ρ x))
    (hρ : ∀ x, ρ₀ x = Algebra.TensorProduct.map (AlgHom.id k A) π (ρ x))
    (hσ : ∀ x, σ₀ x = Algebra.TensorProduct.map (AlgHom.id k P) r (σ x))
    (x : A) :
    σ₀ (a x) = Algebra.TensorProduct.map a i (ρ₀ x) := by
  rw [hσ, h, hρ]
  change ((Algebra.TensorProduct.map (AlgHom.id k P) r).comp (Algebra.TensorProduct.map a f)) (ρ x) =
    ((Algebra.TensorProduct.map a i).comp (Algebra.TensorProduct.map (AlgHom.id k A) π)) (ρ x)
  rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    AlgHom.id_comp, AlgHom.comp_id, hGroup]

end EValuesFactorization
