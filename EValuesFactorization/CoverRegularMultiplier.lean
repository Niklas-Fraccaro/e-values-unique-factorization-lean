import EValuesFactorization.CentralCoverKernel

/-! The residual multiplier of the cyclic action is regular and factors through the kernel. -/

noncomputable section

namespace EValuesFactorization

open WideE

universe u

variable {k Q H A B : Type u} [Field k] [CommRing Q] [CommRing H]
  [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [HopfAlgebra k Q] [HopfAlgebra k H]

/-- Compose the regular multiplier of a cyclic step on the trivialized
cover, using the deck pullback on the base and the lifted group automorphism. -/
def coverRegularMultiplier
    (ρ : B ≃ₐ[k] B) (θ : H →ₐc[k] H) (σ : H →ₐ[k] B) : ℕ → H →ₐ[k] B
  | 0 => hopfPointOne
  | n + 1 => hopfPointMul ((ρ ^ n).toAlgHom.comp σ)
      ((coverRegularMultiplier ρ θ σ n).comp (θ : H →ₐ[k] H))

/-- Computing the regular multiplier commutes with the map to the
downstairs quotient and the refinement of the cyclic coordinate. -/
theorem coverRegularMultiplier_precompose
    (j : Q →ₐc[k] H) (f : A →ₐ[k] B)
    {ρ₀ : A ≃ₐ[k] A} {ρ : B ≃ₐ[k] B}
    {θ₀ : Q →ₐc[k] Q} {θ : H →ₐc[k] H}
    {σ₀ : Q →ₐ[k] A} {σ : H →ₐ[k] B}
    (hρ : ∀ a, ρ (f a) = f (ρ₀ a))
    (hθ : ∀ a, θ (j a) = j (θ₀ a))
    (hσ : hopfPointPrecompose j σ = f.comp σ₀) (n : ℕ) :
    hopfPointPrecompose j (coverRegularMultiplier ρ θ σ n) =
      f.comp (coverRegularMultiplier ρ₀ θ₀ σ₀ n) := by
  letI : Group (Q →ₐ[k] B) := hopfPointGroup
  letI : Group (H →ₐ[k] B) := hopfPointGroup
  have hPow (r : ℕ) (a : A) : (ρ ^ r) (f a) = f ((ρ₀ ^ r) a) := by
    induction r with
    | zero => rfl
    | succ r hr => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hρ]
  induction n with
  | zero =>
    change (hopfPointPrecompose (A := B) j) (1 : H →ₐ[k] B) =
      f.comp (hopfPointOne : Q →ₐ[k] A)
    rw [map_one, hopfPointOne_postcompose]
    rfl
  | succ n hn =>
    let g₁ := (ρ ^ n).toAlgHom.comp σ
    let g₂ := (coverRegularMultiplier ρ θ σ n).comp (θ : H →ₐ[k] H)
    have h₁ : hopfPointPrecompose j g₁ = f.comp ((ρ₀ ^ n).toAlgHom.comp σ₀) := by
      apply AlgHom.ext
      intro a
      have h := DFunLike.congr_fun hσ a
      change σ (j a) = f (σ₀ a) at h
      change (ρ ^ n) (σ (j a)) = f ((ρ₀ ^ n) (σ₀ a))
      rw [h, hPow]
    have h₂ : hopfPointPrecompose j g₂ =
        f.comp ((coverRegularMultiplier ρ₀ θ₀ σ₀ n).comp (θ₀ : Q →ₐ[k] Q)) := by
      apply AlgHom.ext
      intro a
      have h := DFunLike.congr_fun hn (θ₀ a)
      change coverRegularMultiplier ρ θ σ n (θ (j a)) =
        f (coverRegularMultiplier ρ₀ θ₀ σ₀ n (θ₀ a))
      rw [hθ]
      exact h
    have hMul := map_mul (hopfPointPrecompose (A := B) j) g₁ g₂
    change hopfPointPrecompose j (hopfPointMul g₁ g₂) =
      hopfPointMul (hopfPointPrecompose j g₁) (hopfPointPrecompose j g₂) at hMul
    change hopfPointPrecompose j (hopfPointMul g₁ g₂) = f.comp (hopfPointMul _ _)
    rw [hMul, h₁, h₂, hopfPointMul_postcompose]

variable [IsAlgClosed k]

/-- A block of lifted cyclic steps whose downstairs multiplier is the
identity has one constant central multiplier on the connected cover. -/
theorem exists_constant_coverRegularMultiplier
    [Nontrivial B] [PreconnectedSpace (PrimeSpectrum B)]
    (j : Q →ₐc[k] H) (f : A →ₐ[k] B)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    {ρ₀ : A ≃ₐ[k] A} {ρ : B ≃ₐ[k] B}
    {θ₀ : Q →ₐc[k] Q} {θ : H →ₐc[k] H}
    {σ₀ : Q →ₐ[k] A} {σ : H →ₐ[k] B}
    (hρ : ∀ a, ρ (f a) = f (ρ₀ a)) (hθ : ∀ a, θ (j a) = j (θ₀ a))
    (hσ : hopfPointPrecompose j σ = f.comp σ₀) (n : ℕ)
    (hPeriod : coverRegularMultiplier ρ₀ θ₀ σ₀ n = hopfPointOne) :
    ∃ a : H →ₐ[k] k, hopfPointPrecompose j a = hopfPointOne ∧
      coverRegularMultiplier ρ θ σ n = (Algebra.ofId k B).comp a := by
  apply exists_constant_coverKernelPoint j hEtale
  rw [coverRegularMultiplier_precompose j f hρ hθ hσ, hPeriod, hopfPointOne_postcompose]

end EValuesFactorization
