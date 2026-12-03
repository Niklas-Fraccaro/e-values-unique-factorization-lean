import EValuesFactorization.CoverRegularAction

/-! The regular cyclic coordinate action respects the central quotient. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

universe u

variable {k A B Q H : Type u} [Field k] [CommRing A] [CommRing B]
  [CommRing Q] [CommRing H] [Algebra k A] [Algebra k B] [HopfAlgebra k Q] [HopfAlgebra k H]

/-- Refining the cyclic component and pulling back the semisimple
coordinates intertwines the skew steps as regular morphisms. -/
theorem regularCoverCoordinateStep_natural
    (j : Q →ₐc[k] H) (f : A →ₐ[k] B) {ρ₀ : A ≃ₐ[k] A} {ρ : B ≃ₐ[k] B}
    {θ₀ : Q →ₐc[k] Q} {θ : H →ₐc[k] H} {σ₀ : Q →ₐ[k] A} {σ : H →ₐ[k] B}
    (hρ : ∀ a, ρ (f a) = f (ρ₀ a)) (hθ : ∀ z, θ (j z) = j (θ₀ z))
    (hσ : hopfPointPrecompose j σ = f.comp σ₀) :
    (regularCoverCoordinateStep ρ θ σ).comp (Algebra.TensorProduct.map f (j : Q →ₐ[k] H)) =
      (Algebra.TensorProduct.map f (j : Q →ₐ[k] H)).comp (regularCoverCoordinateStep ρ₀ θ₀ σ₀) := by
  let l₀ : A →ₐ[k] A ⊗[k] Q := Algebra.TensorProduct.includeLeft
  let r₀ : Q →ₐ[k] A ⊗[k] Q := Algebra.TensorProduct.includeRight
  let l : B →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeLeft
  let r : H →ₐ[k] B ⊗[k] H := Algebra.TensorProduct.includeRight
  let j₀ : Q →ₐ[k] H := j
  let g := Algebra.TensorProduct.map f j₀
  let ψ := regularCoverCoordinateStep ρ θ σ
  let ψ₀ := regularCoverCoordinateStep ρ₀ θ₀ σ₀
  letI : Group (Q →ₐ[k] B ⊗[k] H) := hopfPointGroup
  letI : Group (H →ₐ[k] B ⊗[k] H) := hopfPointGroup
  have hl : g.comp l₀ = l.comp f := AlgHom.ext fun a => by
    change (Algebra.TensorProduct.map f j₀) (a ⊗ₜ[k] (1 : Q)) = f a ⊗ₜ[k] (1 : H)
    rw [Algebra.TensorProduct.map_tmul, map_one]
  have hr : g.comp r₀ = r.comp j₀ := AlgHom.ext fun a => by
    change (Algebra.TensorProduct.map f j₀) ((1 : A) ⊗ₜ[k] a) = (1 : B) ⊗ₜ[k] j₀ a
    rw [Algebra.TensorProduct.map_tmul, map_one]
  change ψ.comp g = g.comp ψ₀
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro a
    change ψ (g (l₀ a)) = g (ψ₀ (l₀ a))
    have hLeft (b : A) : g (l₀ b) = l (f b) := AlgHom.congr_fun hl b
    rw [hLeft, regularCoverCoordinateStep_left, regularCoverCoordinateStep_left, hLeft, hρ]
  · change (ψ.comp g).comp r₀ = (g.comp ψ₀).comp r₀
    rw [AlgHom.comp_assoc, hr, ← AlgHom.comp_assoc, AlgHom.comp_assoc g ψ₀ r₀,
      regularCoverCoordinateStep_right, regularCoverCoordinateStep_right, hopfPointMul_postcompose]
    have hFirst : hopfPointPrecompose j (l.comp σ) = g.comp (l₀.comp σ₀) := by
      change (l.comp σ).comp j₀ = _
      rw [AlgHom.comp_assoc, show σ.comp j₀ = f.comp σ₀ from hσ,
        ← AlgHom.comp_assoc, ← hl, AlgHom.comp_assoc]
    have hSecond : hopfPointPrecompose j (r.comp (θ : H →ₐ[k] H)) =
        g.comp (r₀.comp (θ₀ : Q →ₐ[k] Q)) := by
      apply AlgHom.ext
      intro a
      change r (θ (j a)) = g (r₀ (θ₀ a))
      rw [hθ]
      exact (AlgHom.congr_fun hr (θ₀ a)).symm
    have hMul := map_mul (hopfPointPrecompose (A := B ⊗[k] H) j) (l.comp σ)
      (r.comp (θ : H →ₐ[k] H))
    change (hopfPointMul (l.comp σ) (r.comp (θ : H →ₐ[k] H))).comp j₀ =
      hopfPointMul (hopfPointPrecompose j (l.comp σ)) (hopfPointPrecompose j (r.comp (θ : H →ₐ[k] H))) at hMul
    rw [hMul, hFirst, hSecond]

end EValuesFactorization
