import Mathlib.RingTheory.Etale.Kaehler

/-! Derivations extend uniquely across formally étale maps. -/

namespace EValuesFactorization

noncomputable section

open KaehlerDifferential

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra.FormallyEtale R S]
  {M : Type} [AddCommGroup M] [Module k M] [Module R M] [Module S M]
  [IsScalarTower k R M] [IsScalarTower k S M] [IsScalarTower R S M]

/-- A derivation into an `S`-module has an extension to a formally étale `R`-algebra `S`. -/
def extendDerivationOfFormallyEtale (δ : Derivation k R M) : Derivation k S M :=
  ((δ.liftKaehlerDifferential.liftBaseChange S).comp
    (tensorKaehlerEquivOfFormallyEtale k R S).symm.toLinearMap).compDer (D k S)

@[simp] theorem extendDerivationOfFormallyEtale_algebraMap (δ : Derivation k R M) (r : R) :
    extendDerivationOfFormallyEtale (S := S) δ (algebraMap R S r) = δ r := by
  change δ.liftKaehlerDifferential.liftBaseChange S
    ((tensorKaehlerEquivOfFormallyEtale k R S).symm (D k S (algebraMap R S r))) = δ r
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, δ.liftKaehlerDifferential_comp_D]

theorem derivation_eq_of_formallyEtale {δ₁ δ₂ : Derivation k S M}
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r)) : δ₁ = δ₂ := by
  have he : δ₁.liftKaehlerDifferential = δ₂.liftKaehlerDifferential := by
    apply (isBaseChange_of_formallyEtale k R S).algHom_ext'
    apply Derivation.liftKaehlerDifferential_unique
    ext r
    change δ₁.liftKaehlerDifferential (map k k R S (D k R r)) =
      δ₂.liftKaehlerDifferential (map k k R S (D k R r))
    simpa only [map_D, Derivation.liftKaehlerDifferential_comp_D] using h r
  ext x
  exact (δ₁.liftKaehlerDifferential_comp_D x).symm.trans
    ((LinearMap.congr_fun he (D k S x)).trans (δ₂.liftKaehlerDifferential_comp_D x))

end

end EValuesFactorization
