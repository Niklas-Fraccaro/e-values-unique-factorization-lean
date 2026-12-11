import EValuesFactorization.ValuationInertiaQuotients
import Mathlib.GroupTheory.Index

/-! The kernel of restriction in a tower is the relative inertia group. -/

namespace EValuesFactorization

noncomputable section

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem mem_valuationInertia_iff_residue (W : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ valuationInertia (K := K) W ↔
      σ • W = W ∧
        ∀ x : W, ∃ y : W, y ∈ IsLocalRing.maximalIdeal W ∧ (y : L) = σ (x : L) - (x : L) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.property, fun x => ⟨g • x - x, ?_, rfl⟩⟩
    have h : MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g = 1 := hg
    apply Ideal.Quotient.eq.mp
    exact DFunLike.congr_fun h (IsLocalRing.residue W x)
  · rintro ⟨h, hx⟩
    let g : W.decompositionSubgroup K := ⟨σ, h⟩
    refine ⟨g, ?_, rfl⟩
    change MulSemiringAction.toRingAut (W.decompositionSubgroup K) (IsLocalRing.ResidueField W) g = 1
    apply RingEquiv.ext
    intro r
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, hy, he⟩ := hx x
    apply Ideal.Quotient.eq.mpr
    exact (Subtype.ext he : y = g • x - x) ▸ hy

set_option maxHeartbeats 850000 in
/-- The kernel of the restriction of inertia to a normal intermediate field
is the inertia of the relative extension over that field. -/
def valuationInertiaRestrictionKerEquivOfTower
    (W : ValuationSubring L) (F : Type*) [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] [Normal K F] :
    ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F).comp
        (valuationInertia (K := K) W).subtype).ker ≃* valuationInertia (K := F) W := by
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F
  let I := valuationInertia (K := K) W
  have hFix (g : L ≃ₐ[K] L) (hg : r g = 1) (a : F) :
      g (algebraMap F L a) = algebraMap F L a := by
    have he := g.restrictNormal_commutes F a
    change algebraMap F L ((r g) a) = g (algebraMap F L a) at he
    rw [hg] at he
    exact he.symm
  let e (g : L ≃ₐ[K] L) (hg : r g = 1) : L ≃ₐ[F] L :=
    { g.toRingEquiv with commutes' := hFix g hg }
  have hr (g : L ≃ₐ[F] L) : r (g.restrictScalars K) = 1 := by
    apply AlgEquiv.ext
    intro a
    apply (algebraMap F L).injective
    change algebraMap F L (((g.restrictScalars K).restrictNormal F) a) = algebraMap F L a
    rw [AlgEquiv.restrictNormal_commutes]
    exact g.commutes a
  have hIn (g : L ≃ₐ[F] L) : g.restrictScalars K ∈ I ↔ g ∈ valuationInertia (K := F) W := by
    rw [mem_valuationInertia_iff_residue, mem_valuationInertia_iff_residue]
    rfl
  refine
    { toFun := fun g => ⟨e g.val.val g.property, (hIn (e g.val.val g.property)).mp g.val.property⟩
      invFun := fun g => ⟨⟨g.val.restrictScalars K, (hIn g.val).mpr g.property⟩, hr g.val⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro g
    apply Subtype.ext
    apply Subtype.ext
    exact AlgEquiv.ext fun _ => rfl
  · intro g
    apply Subtype.ext
    exact AlgEquiv.ext fun _ => rfl
  · intro g h
    apply Subtype.ext
    exact AlgEquiv.ext fun _ => rfl

/-- For a normal intermediate field, the restriction kernel is the relative inertia. -/
def valuationInertiaRestrictionKerEquiv
    (W : ValuationSubring L) (F : IntermediateField K L) [Normal K F] :
    ((AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F).comp
        (valuationInertia (K := K) W).subtype).ker ≃* valuationInertia (K := F) W :=
  valuationInertiaRestrictionKerEquivOfTower W F

set_option maxHeartbeats 1000000 in
/-- Once the orders obey the ramification-index product formula, restriction
onto the lower inertia group is surjective. -/
theorem map_valuationInertia_restrict_eq_of_card_of_tower
    [FiniteDimensional K L] (W : ValuationSubring L) (F : Type*) [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] [Normal K F] [FiniteDimensional K F] [FiniteDimensional F L]
    (hCard : Nat.card (valuationInertia (K := K) W) =
      Nat.card (valuationInertia (K := F) W) *
        Nat.card (valuationInertia (K := K) (W.comap (algebraMap F L)))) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) := by
  letI : Fintype (L ≃ₐ[K] L) := AlgEquiv.fintype K L
  letI : Fintype (F ≃ₐ[K] F) := AlgEquiv.fintype K F
  letI : Fintype (L ≃ₐ[F] L) := AlgEquiv.fintype F L
  let I := valuationInertia (K := K) W
  let J := valuationInertia (K := K) (W.comap (algebraMap F L))
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F
  let f := r.comp I.subtype
  have hRange : f.range = I.map r := by
    ext g
    exact ⟨fun ⟨s, hs⟩ => ⟨s.val, s.property, hs⟩, fun ⟨s, hs, hEq⟩ => ⟨⟨s, hs⟩, hEq⟩⟩
  have hKer := Nat.card_congr (valuationInertiaRestrictionKerEquivOfTower (K := K) W F).toEquiv
  have hSize := f.ker.index_mul_card
  rw [Subgroup.index_ker, hRange, hKer, hCard, mul_comm] at hSize
  have hEq : Nat.card (I.map r) = Nat.card J := Nat.eq_of_mul_eq_mul_left Nat.card_pos hSize
  exact Subgroup.eq_of_le_of_card_ge (map_valuationInertia_restrict_le_of_tower W F) hEq.ge

/-- Restriction is surjective once the inertia orders multiply in the tower. -/
theorem map_valuationInertia_restrict_eq_of_card
    [FiniteDimensional K L] (W : ValuationSubring L) (F : IntermediateField K L) [Normal K F]
    (hCard : Nat.card (valuationInertia (K := K) W) =
      Nat.card (valuationInertia (K := F) W) *
        Nat.card (valuationInertia (K := K) (W.comap (algebraMap F L)))) :
    (valuationInertia (K := K) W).map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) F) =
      valuationInertia (K := K) (W.comap (algebraMap F L)) :=
  map_valuationInertia_restrict_eq_of_card_of_tower W F hCard

end

end EValuesFactorization
