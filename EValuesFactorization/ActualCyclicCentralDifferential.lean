import EValuesFactorization.ActualCyclicCentralCover
import EValuesFactorization.CoverBaseChangeEquivalence

/-! The exact corrected cyclic lift carries the extended derivation. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {S J H : Type} [CommRing S] [CommRing J] [CommRing H]
  [Algebra κ S] [HopfAlgebra κ J] [HopfAlgebra κ H]

set_option maxHeartbeats 1300000 in
/-- Once the marked central covering map intertwines the cyclic action, its
unique extended derivation respects both the deck action and the connected
group action. It extends the original derivation through that same map. -/
theorem exists_actualCyclicCentralCoverDerivation
    (j : J →ₐc[κ] H)
    (hFinite : letI : Algebra J H := (j : J →ₐ[κ] H).toRingHom.toAlgebra; Module.Finite J H)
    (hEtale : letI : Algebra J H := (j : J →ₐ[κ] H).toRingHom.toAlgebra; Algebra.Etale J H)
    (q e : ℕ) (he : 0 < e)
    (ρ₀ : S →ₐ[κ] S ⊗[κ] J)
    (p : S ≃ₐ[κ] R ⊗[κ] J)
    (hp : ∀ a, productConstantCoaction κ R J (p a) =
      Algebra.TensorProduct.map p.toAlgHom (AlgHom.id κ J) (ρ₀ a))
    (d₀ : Derivation κ S S)
    (hd₀ : ∀ a, tensorDerivation d₀ (ρ₀ a) = ρ₀ (d₀ a))
    (E₀ : S ≃ₐ[κ] S) (E : (R ⊗[κ] H) ≃ₐ[κ] R ⊗[κ] H)
    (hE₀ : ∀ a, d₀ (E₀ a) = E₀ (d₀ a)) :
    let F := (Algebra.TensorProduct.map (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom
    (∀ a, E (F a) = F (E₀ a)) →
    ∃ D : Derivation κ (R ⊗[κ] H) (R ⊗[κ] H),
      (∀ a, D (F a) = F (d₀ a)) ∧ (∀ b, D (E b) = E (D b)) ∧
      ∀ b, tensorDerivation D (productConstantCoaction κ R H b) =
        productConstantCoaction κ R H (D b) := by
  intro F hDeck
  let j₀ : J →ₐ[κ] H := j
  letI : Algebra J H := j₀.toRingHom.toAlgebra
  letI : IsScalarTower κ J H := IsScalarTower.of_algHom j₀
  letI : Module.Finite J H := hFinite
  letI : Algebra.Etale J H := hEtale
  let f := Algebra.TensorProduct.map (kummerAlgHom κ e) j₀
  let ψ₀ : (R ⊗[κ] J) ≃ₐ[κ] R ⊗[κ] J := (p.symm.trans E₀).trans p
  have hψ₀ (a : S) : ψ₀ (p a) = p (E₀ a) := by
    change p (E₀ (p.symm (p a))) = _
    rw [p.symm_apply_apply]
  obtain ⟨δ, hδ, hCo⟩ :=
    exists_equivariantCoverDerivation_of_equiv p.symm d₀ ρ₀ (productConstantCoaction κ R J) hd₀ hp
  have hδ' (a : S) : δ (p a) = p (d₀ a) := by
    apply p.symm.injective
    change p.symm (δ (p a)) = p.symm (p (d₀ a))
    rw [hδ, p.symm_apply_apply, p.symm_apply_apply]
  have hδDeck (b : R ⊗[κ] J) : δ (ψ₀ b) = ψ₀ (δ b) := by
    obtain ⟨a, rfl⟩ := p.surjective b
    rw [hψ₀, hδ', hδ', hψ₀, hE₀]
  have hE : E.toAlgHom.comp f = f.comp ψ₀.toAlgHom := by
    apply AlgHom.ext
    intro b
    obtain ⟨a, rfl⟩ := p.surjective b
    change E (F a) = f (ψ₀ (p a))
    rw [hψ₀]
    exact hDeck a
  obtain ⟨D, ⟨hD, hDE⟩, _⟩ :=
    exists_centralKummerProduct_derivation q e he δ ψ₀.toAlgHom E.toAlgHom hδDeck hE
  refine ⟨D, fun a => ?_, hDE, ?_⟩
  · change D (f (p a)) = f (p (d₀ a))
    exact (hD (p a)).trans (congrArg f (hδ' a))
  · exact centralKummerProduct_coaction_differential j rfl q e he δ D hCo hD

end EValuesFactorization
