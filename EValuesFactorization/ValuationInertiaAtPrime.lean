import EValuesFactorization.FiniteInertiaCardinality
import EValuesFactorization.ValuationInertiaQuotients
import Mathlib.RingTheory.Localization.Ideal

/-! Comparing inertia in a valuation subring with the inertia of its center. -/

namespace EValuesFactorization

noncomputable section

open scoped Pointwise

section Comparison

variable {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra B L] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
  [FiniteDimensional K L] [IsIntegralClosure B A L]
  (W : ValuationSubring L) [Algebra B W] [IsScalarTower B W L]
  (q : Ideal B) [q.IsMaximal] [IsLocalization q.primeCompl W]
  (hC : (IsLocalRing.maximalIdeal W).comap (algebraMap B W) = q)

include hC

set_option maxHeartbeats 1050000 in
private theorem mem_decomposition_iff_center (σ : L ≃ₐ[K] L) :
    σ ∈ W.decompositionSubgroup K ↔
      galRestrict A K L B σ ∈ MulAction.stabilizer (B ≃ₐ[A] B) q := by
  let e := galRestrict A K L B
  have hAct (g : W.decompositionSubgroup K) (b : B) :
      g • algebraMap B W b = algebraMap B W (e g.val b) := by
    apply Subtype.ext
    change g.val (algebraMap W L (algebraMap B W b)) = algebraMap W L (algebraMap B W (e g.val b))
    rw [← IsScalarTower.algebraMap_apply B W L, ← IsScalarTower.algebraMap_apply B W L]
    exact (algebraMap_galRestrict_apply A g.val b).symm
  constructor
  · intro h
    let g : W.decompositionSubgroup K := ⟨σ, h⟩
    have hQ : q.comap (e σ).toRingHom = q := by
      ext b
      change e σ b ∈ q ↔ b ∈ q
      rw [← hC]
      change algebraMap B W (e σ b) ∈ IsLocalRing.maximalIdeal W ↔
        algebraMap B W b ∈ IsLocalRing.maximalIdeal W
      rw [← hAct g b, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
      change ¬ IsUnit ((MulSemiringAction.toRingAut _ W g) (algebraMap B W b)) ↔
        ¬ IsUnit (algebraMap B W b)
      exact not_congr (isUnit_map_iff _ _)
    change Ideal.map (e σ).toRingHom q = q
    exact (congrArg (Ideal.map (e σ).toRingHom) hQ.symm).trans
      (q.map_comap_eq_self_of_equiv (e σ))
  · intro h
    have hQ : Ideal.map (e σ).toRingHom q = q := h
    have hQmap (b : B) : e σ b ∈ q ↔ b ∈ q := by
      change b ∈ q.comap (e σ).toRingHom ↔ b ∈ q
      have h' : q.comap (e σ).toRingHom = q := by
        calc
          q.comap (e σ).toRingHom = (q.map (e σ).toRingHom).comap (e σ).toRingHom :=
            congrArg (Ideal.comap (e σ).toRingHom) hQ.symm
          _ = q := by
            rw [Ideal.comap_map_of_surjective (e σ).toRingHom (e σ).surjective,
              Ideal.comap_bot_of_injective (e σ).toRingHom (e σ).injective, sup_bot_eq]
      rw [h']
    have maintain (τ : L ≃ₐ[K] L) (hτ : ∀ b, e τ b ∈ q ↔ b ∈ q) (y : W) : τ y ∈ W := by
      have hM : q.primeCompl ≤ q.primeCompl.comap (e τ).toRingHom := fun b hb => (hτ b).not.mpr hb
      let j : W →+* W := IsLocalization.map (M := q.primeCompl) (T := q.primeCompl) W (e τ).toRingHom hM
      have hJ : (algebraMap W L).comp j = τ.toRingEquiv.toRingHom.comp (algebraMap W L) := by
        apply IsLocalization.ringHom_ext q.primeCompl
        ext b
        change algebraMap W L (j (algebraMap B W b)) = τ (algebraMap W L (algebraMap B W b))
        rw [IsLocalization.map_eq, ← IsScalarTower.algebraMap_apply B W L,
          ← IsScalarTower.algebraMap_apply B W L]
        exact algebraMap_galRestrict_apply A τ b
      exact DFunLike.congr_fun hJ y ▸ (j y).property
    have hInv (b : B) : e σ⁻¹ b ∈ q ↔ b ∈ q := by
      rw [← hQmap (e σ⁻¹ b), map_inv]
      change e σ ((e σ).symm b) ∈ q ↔ b ∈ q
      rw [(e σ).apply_symm_apply]
    change σ • W = W
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    refine ⟨fun hy => ?_, fun hy => maintain σ⁻¹ hInv ⟨y, hy⟩⟩
    have h' := maintain σ hQmap ⟨σ⁻¹ y, hy⟩
    change σ (σ.symm y) ∈ W at h'
    rwa [σ.apply_symm_apply] at h'

set_option maxHeartbeats 1000000 in
private theorem residue_action_eq_one_iff_center
    (p : Ideal A) [q.LiesOver p] (σ : L ≃ₐ[K] L)
    (hσ : σ ∈ W.decompositionSubgroup K)
    (hτ : galRestrict A K L B σ ∈ MulAction.stabilizer (B ≃ₐ[A] B) q) :
    (⟨σ, hσ⟩ : W.decompositionSubgroup K) ∈ W.inertiaSubgroup K ↔
      (⟨galRestrict A K L B σ, hτ⟩ : MulAction.stabilizer (B ≃ₐ[A] B) q) ∈
        (Ideal.Quotient.stabilizerHom q p (B ≃ₐ[A] B)).ker := by
  let g : W.decompositionSubgroup K := ⟨σ, hσ⟩
  let τ : MulAction.stabilizer (B ≃ₐ[A] B) q := ⟨galRestrict A K L B σ, hτ⟩
  let m := IsLocalRing.maximalIdeal W
  let j := Ideal.quotientMap m (algebraMap B W) (le_of_eq hC.symm)
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (Ideal.Quotient.mk m) (algebraMap B W b) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    change b ∈ (IsLocalRing.maximalIdeal W).comap (algebraMap B W) at hx
    rwa [hC] at hx
  have hs : Function.Surjective j :=
    IsLocalization.surjective_quotientMap_of_maximal_of_localization q.primeCompl W (hC.symm ▸ inferInstance)
  let r := MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g
  let s := Ideal.Quotient.stabilizerHom q p (B ≃ₐ[A] B) τ
  have he (x : B ⧸ q) : r (j x) = j (s x) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsLocalRing.residue W (g • algebraMap B W b) =
      IsLocalRing.residue W (algebraMap B W (galRestrict A K L B σ b))
    congr 1
    apply Subtype.ext
    change σ (algebraMap W L (algebraMap B W b)) =
      algebraMap W L (algebraMap B W (galRestrict A K L B σ b))
    rw [← IsScalarTower.algebraMap_apply B W L, ← IsScalarTower.algebraMap_apply B W L]
    exact (algebraMap_galRestrict_apply A σ b).symm
  change r = 1 ↔ s = 1
  constructor
  · intro hr
    exact AlgEquiv.ext fun x => hj ((he x).symm.trans (by rw [hr]; rfl))
  · intro hs'
    apply RingEquiv.ext
    intro z
    obtain ⟨x, rfl⟩ := hs z
    rw [he, hs']
    rfl

/-- For a valuation obtained by localization at a maximal ideal, its inertia
equals the kernel of the action on the prime quotient under Galois restriction. -/
theorem map_valuationInertia_galRestrict_eq (p : Ideal A) [q.LiesOver p] :
    (valuationInertia (K := K) W).map (galRestrict A K L B).toMonoidHom =
      ((Ideal.Quotient.stabilizerHom q p (B ≃ₐ[A] B)).ker).map
        (MulAction.stabilizer (B ≃ₐ[A] B) q).subtype := by
  ext τ
  constructor
  · rintro ⟨σ, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨⟨galRestrict A K L B g.val, (mem_decomposition_iff_center W q hC g.val).mp g.property⟩, ?_, rfl⟩
    exact (residue_action_eq_one_iff_center W q hC p g.val g.property _).mp hg
  · rintro ⟨s, hs, rfl⟩
    let e := galRestrict A K L B
    let σ := e.symm s.val
    have hτ : e σ ∈ MulAction.stabilizer (B ≃ₐ[A] B) q :=
      (e.apply_symm_apply s.val).symm ▸ s.property
    have hσ := (mem_decomposition_iff_center W q hC σ).mpr hτ
    refine ⟨σ, ⟨⟨σ, hσ⟩, (residue_action_eq_one_iff_center W q hC p σ hσ hτ).mpr ?_, rfl⟩,
      e.apply_symm_apply s.val⟩
    have he : (⟨e σ, hτ⟩ : MulAction.stabilizer (B ≃ₐ[A] B) q) = s := Subtype.ext (e.apply_symm_apply s.val)
    rwa [he]

end Comparison

set_option maxHeartbeats 850000 in
/-- The valuation inertia of a localized prime in a finite Galois
normalization has order equal to the ramification index. -/
theorem card_valuationInertia_eq_ramificationIdx
    {A B K L : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] [IsGalois K L] [IsIntegralClosure B A L]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) [CharZero (A ⧸ p)] (q : Ideal B) [q.IsMaximal]
    [q.LiesOver p] (W : ValuationSubring L) [Algebra B W] [IsScalarTower B W L]
    [IsLocalization q.primeCompl W]
    (hC : (IsLocalRing.maximalIdeal W).comap (algebraMap B W) = q) :
    Nat.card (valuationInertia (K := K) W) = Ideal.ramificationIdx (algebraMap A B) p q := by
  let e := galRestrict A K L B
  let I := valuationInertia (K := K) W
  let H := MulAction.stabilizer (B ≃ₐ[A] B) q
  let J := (Ideal.Quotient.stabilizerHom q p (B ≃ₐ[A] B)).ker
  calc
    Nat.card I = Nat.card (I.map e.toMonoidHom) := Nat.card_congr (I.equivMapOfInjective _ e.injective).toEquiv
    _ = Nat.card (J.map H.subtype) := congrArg (fun s : Subgroup (B ≃ₐ[A] B) => Nat.card s)
      (map_valuationInertia_galRestrict_eq (K := K) W q hC p)
    _ = Nat.card J := (Nat.card_congr (J.equivMapOfInjective _ Subtype.val_injective).toEquiv).symm
    _ = _ := card_primeInertia_eq_ramificationIdx (K := K) (L := L) p hp q

end

end EValuesFactorization
