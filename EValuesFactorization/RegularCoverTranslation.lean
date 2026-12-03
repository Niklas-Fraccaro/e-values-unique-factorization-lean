import EValuesFactorization.NormalizationMorphisms
import EValuesFactorization.PrincipalChartTranslations

/-! Lifted field translations extend to the affine normalization and can be marked at an identity point. -/

noncomputable section

open WideE

namespace EValuesFactorization

variable {k A S K : Type*} [Field k] [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
  [Algebra A S] [IsScalarTower k A S] [Algebra.IsIntegral A S] [IsIntegrallyClosed S]
  [Field K] [Algebra k K] [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]

local notation "ι₀" => (IsScalarTower.toAlgHom k A S)
local notation "j₀" => (IsScalarTower.toAlgHom k S K)

/-- A field automorphism over a lower automorphism restricts to a regular
automorphism of the integral normal cover, with the same lower map. -/
theorem exists_regularCoverEquiv_of_fractionEquiv (t : A ≃ₐ[k] A) (f : K ≃ₐ[k] K)
    (hf : f.toAlgHom.comp ((j₀).comp ι₀) = (j₀).comp ((ι₀).comp t.toAlgHom)) :
    ∃ e : S ≃ₐ[k] S, (j₀).comp e.toAlgHom = f.toAlgHom.comp j₀ ∧
      e.toAlgHom.comp ι₀ = (ι₀).comp t.toAlgHom := by
  have h₁ : (j₀).comp ((ι₀).comp t.toAlgHom) = (f.toAlgHom.comp j₀).comp ι₀ :=
    hf.symm.trans (AlgHom.comp_assoc _ _ _).symm
  have h₂ : (j₀).comp ((ι₀).comp t.symm.toAlgHom) = (f.symm.toAlgHom.comp j₀).comp ι₀ := by
    apply AlgHom.ext
    intro a
    apply f.injective
    change f (j₀ (ι₀ (t.symm a))) = f (f.symm (j₀ (ι₀ a)))
    rw [f.apply_symm_apply, show f (j₀ (ι₀ (t.symm a))) = j₀ (ι₀ (t (t.symm a))) from
      AlgHom.congr_fun hf (t.symm a), t.apply_symm_apply]
  obtain ⟨g, hg, _⟩ := existsUnique_regularMap_of_integral_extension ((ι₀).comp t.toAlgHom)
    (f.toAlgHom.comp j₀) (congrArg AlgHom.toRingHom h₁)
  obtain ⟨g', hg', _⟩ := existsUnique_regularMap_of_integral_extension ((ι₀).comp t.symm.toAlgHom)
    (f.symm.toAlgHom.comp j₀) (congrArg AlgHom.toRingHom h₂)
  have hLeft (a : S) : g' (g a) = a := by
    apply IsFractionRing.injective S K
    change j₀ (g' (g a)) = j₀ a
    rw [show j₀ (g' (g a)) = f.symm (j₀ (g a)) from AlgHom.congr_fun hg' (g a),
      show j₀ (g a) = f (j₀ a) from AlgHom.congr_fun hg a, f.symm_apply_apply]
  have hRight (a : S) : g (g' a) = a := by
    apply IsFractionRing.injective S K
    change j₀ (g (g' a)) = j₀ a
    rw [show j₀ (g (g' a)) = f (j₀ (g' a)) from AlgHom.congr_fun hg (g' a),
      show j₀ (g' a) = f.symm (j₀ a) from AlgHom.congr_fun hg' a, f.apply_symm_apply]
  let e : S ≃ₐ[k] S := { g with invFun := g', left_inv := hLeft, right_inv := hRight }
  refine ⟨e, hg, AlgHom.ext fun a => ?_⟩
  apply IsFractionRing.injective S K
  exact (AlgHom.congr_fun hg (ι₀ a)).trans (AlgHom.congr_fun h₁ a).symm

/-- A deck automorphism of a principal chart extends to the whole
normal cover as soon as it fixes every lower coordinate. -/
theorem exists_regularCoverDeckEquiv_of_chartEquiv {T : Type*} [CommRing T] [Algebra k T]
    [Algebra S T] [IsScalarTower k S T] [Algebra T K] [IsScalarTower k T K]
    [IsScalarTower S T K] [IsFractionRing T K] (δ : T ≃ₐ[k] T) :
    let b := IsScalarTower.toAlgHom k S T
    δ.toAlgHom.comp (b.comp ι₀) = b.comp ι₀ →
      ∃ e : S ≃ₐ[k] S, e.toAlgHom.comp ι₀ = ι₀ ∧ b.comp e.toAlgHom = δ.toAlgHom.comp b := by
  intro b hδ
  let F : K ≃ₐ[k] K := IsFractionRing.algEquivOfAlgEquiv δ
  have hF : F.toAlgHom.comp ((j₀).comp ι₀) = (j₀).comp ((ι₀).comp (AlgEquiv.refl : A ≃ₐ[k] A).toAlgHom) := by
    apply AlgHom.ext
    intro a
    change F (algebraMap S K (ι₀ a)) = algebraMap S K (ι₀ a)
    rw [IsScalarTower.algebraMap_apply S T K]
    change F (algebraMap T K (b (ι₀ a))) = algebraMap T K (b (ι₀ a))
    rw [show F (algebraMap T K (b (ι₀ a))) =
      algebraMap T K (δ (b (ι₀ a))) from IsFractionRing.algEquivOfAlgEquiv_algebraMap δ _,
      show δ (b (ι₀ a)) = b (ι₀ a) from AlgHom.congr_fun hδ a]
  obtain ⟨e, he, hBase⟩ := exists_regularCoverEquiv_of_fractionEquiv AlgEquiv.refl F hF
  refine ⟨e, hBase.trans (AlgHom.comp_id _), ?_⟩
  apply AlgHom.ext
  intro x
  apply IsFractionRing.injective T K
  change algebraMap T K (algebraMap S T (e x)) = algebraMap T K (δ (algebraMap S T x))
  rw [← IsScalarTower.algebraMap_apply S T K,
    show algebraMap S K (e x) = F (algebraMap S K x) from AlgHom.congr_fun he x,
    IsScalarTower.algebraMap_apply S T K]
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap δ _

section Marked

variable {H : Type*} [CommRing H] [HopfAlgebra k H]
  [Algebra H S] [IsScalarTower k H S] [Algebra.IsIntegral H S]

/-- A translation preserving the normalization can be adjusted by a deck
automorphism so that it takes the chosen identity to a prescribed point in its fiber. -/
theorem exists_regularCoverTranslation_of_markedPoint (e p : S →ₐ[k] k)
    (he : e.comp (IsScalarTower.toAlgHom k H S) = Bialgebra.counitAlgHom k H)
    (lift : p.comp (IsScalarTower.toAlgHom k H S) ∈
      subgroupOfLiftedTranslations ((j₀).comp (IsScalarTower.toAlgHom k H S)))
    (hDeck : ∀ q : S →ₐ[k] k, q.comp (IsScalarTower.toAlgHom k H S) = p.comp (IsScalarTower.toAlgHom k H S) →
      ∃ δ : S ≃ₐ[k] S, δ.toAlgHom.comp (IsScalarTower.toAlgHom k H S) = IsScalarTower.toAlgHom k H S ∧
        q.comp δ.toAlgHom = p) :
    ∃ T : S ≃ₐ[k] S, T.toAlgHom.comp (IsScalarTower.toAlgHom k H S) =
      (IsScalarTower.toAlgHom k H S).comp (hopfTranslation (p.comp (IsScalarTower.toAlgHom k H S))).toAlgHom ∧
      e.comp T.toAlgHom = p := by
  let i := IsScalarTower.toAlgHom k H S
  obtain ⟨f, hf⟩ := lift
  obtain ⟨g, _, hg⟩ := exists_regularCoverEquiv_of_fractionEquiv (hopfTranslation (p.comp i)) f hf
  have hq : (e.comp g.toAlgHom).comp i = p.comp i := by
    rw [AlgHom.comp_assoc, hg, ← AlgHom.comp_assoc, he]
    exact AlgHom.ext (hopfTranslation_counit (p.comp i))
  obtain ⟨δ, hδ, hp⟩ := hDeck (e.comp g.toAlgHom) hq
  refine ⟨δ.trans g, ?_, ?_⟩
  · change g.toAlgHom.comp (δ.toAlgHom.comp i) = _
    rw [hδ, hg]
  · exact hp

end Marked

end EValuesFactorization
