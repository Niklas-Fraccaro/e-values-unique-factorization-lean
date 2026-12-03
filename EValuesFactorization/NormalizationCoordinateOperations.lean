import EValuesFactorization.NormalizationMorphisms
import WideE.HopfAntipode

/-! Rational multiplication and inversion above the lower group extend canonically. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

open WideE

variable {k A S K L : Type*} [CommRing k] [CommRing A] [CommRing S] [HopfAlgebra k A]
  [Algebra k S] [Algebra A S] [IsScalarTower k A S] [Algebra.IsIntegral A S]
  [Field K] [Algebra k K] [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]
  [Field L] [Algebra k L] [Algebra (S ⊗[k] S) L] [IsScalarTower k (S ⊗[k] S) L]
  [IsFractionRing (S ⊗[k] S) L] [IsIntegrallyClosed S] [IsIntegrallyClosed (S ⊗[k] S)]

local notation "ι₀" => (IsScalarTower.toAlgHom k A S)
local notation "lowerΔ" => (AlgHom.comp (Algebra.TensorProduct.map ι₀ ι₀) (Bialgebra.comulAlgHom k A))
local notation "lowerσ" => (AlgHom.comp ι₀ (hopfAntipodeAlgHom k A))

/-- The two regular operations extend the rational operations and lie over
the exact comultiplication and inversion of the original group. -/
theorem exists_normalizationCoordinateOperations (Δ : S →ₐ[k] L) (σ : S →ₐ[k] K)
    (hΔ : (IsScalarTower.toAlgHom k (S ⊗[k] S) L).comp lowerΔ = Δ.comp ι₀)
    (hσ : (IsScalarTower.toAlgHom k S K).comp lowerσ = σ.comp ι₀) :
    ∃ (d : S →ₐ[k] S ⊗[k] S) (s : S →ₐ[k] S),
      (IsScalarTower.toAlgHom k (S ⊗[k] S) L).comp d = Δ ∧
      (IsScalarTower.toAlgHom k S K).comp s = σ ∧
      d.comp ι₀ = lowerΔ ∧ s.comp ι₀ = lowerσ := by
  have hD₀ : (algebraMap (S ⊗[k] S) L).comp (lowerΔ).toRingHom =
      Δ.toRingHom.comp (algebraMap A S) := congrArg AlgHom.toRingHom hΔ
  have hS₀ : (algebraMap S K).comp (lowerσ).toRingHom =
      σ.toRingHom.comp (algebraMap A S) := congrArg AlgHom.toRingHom hσ
  obtain ⟨d, hd, _⟩ := existsUnique_regularMap_of_integral_extension lowerΔ Δ hD₀
  obtain ⟨s, hs, _⟩ := existsUnique_regularMap_of_integral_extension lowerσ σ hS₀
  refine ⟨d, s, hd, hs, ?_, ?_⟩
  · apply AlgHom.ext
    intro a
    exact IsFractionRing.injective (S ⊗[k] S) L
      ((AlgHom.congr_fun hd (ι₀ a)).trans (AlgHom.congr_fun hΔ a).symm)
  · apply AlgHom.ext
    intro a
    exact IsFractionRing.injective S K
      ((AlgHom.congr_fun hs (ι₀ a)).trans (AlgHom.congr_fun hσ a).symm)

end EValuesFactorization
