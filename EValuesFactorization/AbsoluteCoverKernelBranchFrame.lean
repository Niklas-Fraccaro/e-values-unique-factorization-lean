import EValuesFactorization.AbsoluteCoverBranchMap
import EValuesFactorization.AbsoluteCoverKernelFrame

/-! The identity branch of the absolute cover supplies its relative frame. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct Matrix

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The literal differential branch chart gives one positive frame with
both its connected-cover coaction and its restriction to the finite kernel. -/
theorem exists_absoluteCoverKernelFrame_of_deckBranches
    {k B S H K ι : Type*} [Field k]
    [CommRing B] [CommRing S] [CommRing H] [CommRing K] [Nontrivial S]
    [Fintype ι] [DecidableEq ι] [Algebra k B] [Algebra k S] [Algebra k H] [Algebra k K]
    [Algebra B S] [IsScalarTower k B S] [Module.FaithfullyFlat B S] [Algebra.FiniteType k (ι → H)]
    [IsDomain B] [IsPrincipalIdealRing B]
    (dB : Derivation k B B) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (dB a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a)
    (g : ι → S →ₐ[k] S) (hg : ∀ i a, D (g i a) = g i (D a))
    (i₀ : ι) (hIdentity : ∀ a, g i₀ a = a)
    (ρ : S →ₐ[k] S ⊗[k] H) (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a))
    (E : (S ⊗[B] S) ≃ₐ[S] (ι → S ⊗[k] H))
    (hE : ∀ (a b : S) (i : ι), E (a ⊗ₜ[B] b) i = ((a ⊗ₜ[k] (1 : H)) * ρ (g i b)))
    (γ : H →ₐ[k] K) (ρK : S →ₐ[k] S ⊗[k] K)
    (hρK : ∀ a, Algebra.TensorProduct.map (AlgHom.id k S) γ (ρ a) = ρK a) :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ)
      (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) S)ˣ) (C : Matrix (Fin (d + 1)) (Fin (d + 1)) B),
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ ∧
      matrixDerivative D Y.val = (algebraMap B S).mapMatrix C * Y.val ∧
      Y.val.map ρ.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] H).toRingHom *
          U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom ∧
      (Y.val.map ρK.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] K).toRingHom *
          (U.val.map γ.toRingHom).map
            (Algebra.TensorProduct.includeRight : K →ₐ[k] S ⊗[k] K).toRingHom) ∧
      ∀ a, tensorDerivation D (ρK a) = ρK (D a) := by
  obtain ⟨m, X, hX, hBranch⟩ := exists_absoluteCoverBranchMap dB D hD hC g hg ρ hρ E hE
  letI := pvConstantHopfAlgebra dB D hD m hC
  letI : Algebra.FiniteType k (pvConstantAlgebra dB D hD) := X.group_finiteType
  obtain ⟨f, hf, hρ₀⟩ := hBranch i₀
  have hρ' (a : S) : Algebra.TensorProduct.map (AlgHom.id k S) f (X.coaction a) = ρ a := by
    rw [hρ₀, hIdentity]
  obtain ⟨d, U, Y, C, hGen, hDer, hY, hYK⟩ :=
    exists_absoluteCoverRelativePositiveFundamentalFrame_with_kernel X D hX ρ f hf hρ' γ ρK hρK
  exact ⟨d, U, Y, C, hGen, hDer, hY, hYK, coverCoaction_restrict_differential D ρ hρ γ ρK hρK⟩

end EValuesFactorization
