import EValuesFactorization.RationalLaurentConjugates
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! The conjugate-intersection step of Theorem 12 from rational coordinate charts. -/

namespace EValuesFactorization

noncomputable section

open Function

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- In a rational coordinate, automorphism conjugation forces any element of the
common intersection to be constant with respect to that coordinate. -/
theorem rationalChart_mem_constants_of_mem_all_conjugates
    (E : Subring F) (a : F) (H : IntermediateField K F) (e : F ≃ₐ[H] RatFunc H)
    (hE : ∀ x ∈ E, e x ∈ rationalLaurentSubring H)
    (ha : ∀ σ : F ≃ₐ[K] F, σ a ∈ E) :
    e a ∈ Set.range (algebraMap H (RatFunc H)) := by
  apply rationalLaurent_conjugates_eq_constants
  intro σ
  let t : F ≃ₐ[H] F := (e.trans σ).trans e.symm
  let τ : F ≃ₐ[K] F := t.restrictScalars K
  have hτ : e (τ a) = σ (e a) := e.apply_symm_apply _
  exact hτ ▸ hE (τ a) (ha τ)

/-- Rational coordinate charts and the scalar intersection identify the common
intersection of all conjugates of the value ring. -/
theorem iInf_conjugates_eq_of_rationalCharts
    (B E : Subring F) (hBE : B ≤ E)
    (hBK : ∀ x ∈ B, x ∈ Set.range (algebraMap K F))
    (hScalar : ∀ x ∈ E, x ∈ Set.range (algebraMap K F) → x ∈ B)
    (hChart : ∀ a : F, a ∉ Set.range (algebraMap K F) →
      ∃ (H : IntermediateField K F) (e : F ≃ₐ[H] RatFunc H),
        e a ∉ Set.range (algebraMap H (RatFunc H)) ∧
        ∀ x ∈ E, e x ∈ rationalLaurentSubring H) :
    (⨅ σ : F ≃ₐ[K] F, E.map σ.toRingEquiv.toRingHom) = B := by
  ext a
  rw [Subring.mem_iInf]
  constructor
  · intro ha
    have hInv (σ : F ≃ₐ[K] F) : σ a ∈ E := by
      obtain ⟨x, hx, hxa⟩ := ha σ.symm
      have heq : σ.symm x = a := hxa
      rw [← heq, σ.apply_symm_apply]
      exact hx
    by_contra hba
    have hna : a ∉ Set.range (algebraMap K F) := fun h =>
      hba (hScalar a (hInv (AlgEquiv.refl : F ≃ₐ[K] F)) h)
    obtain ⟨H, e, hea, hE⟩ := hChart a hna
    exact hea (rationalChart_mem_constants_of_mem_all_conjugates E a H e hE hInv)
  · intro ha σ
    obtain ⟨c, hc⟩ := hBK a ha
    refine ⟨a, hBE ha, ?_⟩
    change σ a = a
    rw [← hc, σ.commutes]

/-- If the coefficient ring is proper, some base-field automorphism moves the value ring. -/
theorem exists_conjugate_ne_of_iInf_eq {B E : Subring F} (h : B ≠ E)
    (hInf : (⨅ σ : F ≃ₐ[K] F, E.map σ.toRingEquiv.toRingHom) = B) :
    ∃ σ : F ≃ₐ[K] F, E.map σ.toRingEquiv.toRingHom ≠ E := by
  by_contra! hConj
  exact h (by simpa only [hConj, iInf_const] using hInf.symm)

end

end EValuesFactorization
