import EValuesFactorization.ActualValueSplitStages
import EValuesFactorization.ValueUnitAlgebra
import EValuesFactorization.ValueFractionScalars
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.AlgebraicClosure

/-! The algebraic constants and the images of the units inside the value fields. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

theorem algebraMap_mem_range_iff_isAlgebraic_rat
    {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [Field F] [CharZero F] [Algebra k F] (x : F) :
    x ∈ Set.range (algebraMap k F) ↔ IsAlgebraic ℚ x := by
  letI : IsScalarTower ℚ k F := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast (algebraMap k F) q).symm
  constructor
  · rintro ⟨a, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  · intro hx
    have hx' : x ∈ algebraicClosure k F := mem_algebraicClosure_iff.mpr (hx.tower_top k)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at hx'
    exact IntermediateField.mem_bot.mp hx'

/-- Every field automorphism preserves the image of the algebraic constants. -/
theorem fieldAutomorphism_mem_algebraicScalars_iff
    {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [Field F] [CharZero F] [Algebra k F] (σ : F ≃+* F) (x : F) :
    σ x ∈ Set.range (algebraMap k F) ↔ x ∈ Set.range (algebraMap k F) := by
  rw [algebraMap_mem_range_iff_isAlgebraic_rat, algebraMap_mem_range_iff_isAlgebraic_rat]
  exact isAlgebraic_algHom_iff σ.toRingHom.toRatAlgHom σ.injective

private theorem all_positive_powers_map_iff {F : Type*} [Field F] (σ : F ≃+* F) (x : Fˣ) :
    (∀ n : ℕ, 0 < n → ∃ y : Fˣ, y ^ n = Units.map σ.toMonoidHom x) ↔
      ∀ n : ℕ, 0 < n → ∃ y : Fˣ, y ^ n = x := by
  constructor
  · intro h n hn
    obtain ⟨y, hy⟩ := h n hn
    refine ⟨Units.map σ.symm.toMonoidHom y, Units.ext ?_⟩
    have hy' := congrArg (fun u : Fˣ => σ.symm (u : F)) hy
    change σ.symm ((y : F) ^ n) = σ.symm (σ (x : F)) at hy'
    change (σ.symm (y : F)) ^ n = (x : F)
    simpa only [map_pow, RingEquiv.symm_apply_apply] using hy'
  · intro h n hn
    obtain ⟨y, rfl⟩ := h n hn
    exact ⟨Units.map σ.toMonoidHom y, (map_pow (Units.map σ.toMonoidHom) y n).symm⟩

/-- An abstract automorphism of the strict value field preserves the image of the ring's units. -/
theorem strictValueUnitImage_automorphism_iff
    (σ : FractionRing StrictEUnit.strictEValueSubring ≃+* FractionRing StrictEUnit.strictEValueSubring)
    (x : (FractionRing StrictEUnit.strictEValueSubring)ˣ) :
    Units.map σ.toMonoidHom x ∈ Set.range (Units.map
        (algebraMap StrictEUnit.strictEValueSubring (FractionRing StrictEUnit.strictEValueSubring)).toMonoidHom) ↔
      x ∈ Set.range (Units.map
        (algebraMap StrictEUnit.strictEValueSubring (FractionRing StrictEUnit.strictEValueSubring)).toMonoidHom) := by
  rw [strictValueUnit_iff_all_positive_powers, strictValueUnit_iff_all_positive_powers]
  exact all_positive_powers_map_iff σ x

/-- An abstract automorphism of the broad value field preserves the image of the ring's units. -/
theorem wideValueUnitImage_automorphism_iff
    (σ : FractionRing WideE.valueSubring ≃+* FractionRing WideE.valueSubring)
    (x : (FractionRing WideE.valueSubring)ˣ) :
    Units.map σ.toMonoidHom x ∈ Set.range (Units.map
        (algebraMap WideE.valueSubring (FractionRing WideE.valueSubring)).toMonoidHom) ↔
      x ∈ Set.range (Units.map
        (algebraMap WideE.valueSubring (FractionRing WideE.valueSubring)).toMonoidHom) := by
  rw [wideValueUnit_iff_all_positive_powers, wideValueUnit_iff_all_positive_powers]
  exact all_positive_powers_map_iff σ x

private theorem adjoin_unitValues_map_eq {k F R : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [Field F] [CharZero F] [Algebra k F] [CommRing R] (f : R →+* F) (σ : F ≃+* F)
    (hσ : ∀ x : Fˣ, Units.map σ.toMonoidHom x ∈ Set.range (Units.map f.toMonoidHom) ↔
      x ∈ Set.range (Units.map f.toMonoidHom)) :
    ((Algebra.adjoin k (Set.range fun u : Rˣ => f (u : R))).toSubring).map σ.toRingHom =
      (Algebra.adjoin k (Set.range fun u : Rˣ => f (u : R))).toSubring := by
  let U := Set.range fun u : Rˣ => f (u : R)
  let V := Set.range (Units.map f.toMonoidHom)
  have hUV (x : Fˣ) : (x : F) ∈ U ↔ x ∈ V :=
    ⟨fun ⟨u, hu⟩ => ⟨u, Units.ext hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg Units.val hu⟩⟩
  have hU : σ '' U = U := by
    ext z
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact (hUV _).2 ((hσ (Units.map f.toMonoidHom u)).2 ⟨u, rfl⟩)
    · rintro ⟨u, rfl⟩
      let x := Units.map σ.symm.toMonoidHom (Units.map f.toMonoidHom u)
      have hx : Units.map σ.toMonoidHom x = Units.map f.toMonoidHom u :=
        Units.ext (σ.apply_symm_apply _)
      refine ⟨(x : F), (hUV x).2 ((hσ x).1 ?_), σ.apply_symm_apply _⟩
      rw [hx]
      exact ⟨u, rfl⟩
  have hk : σ '' Set.range (algebraMap k F) = Set.range (algebraMap k F) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (fieldAutomorphism_mem_algebraicScalars_iff σ x).2 hx
    · intro hz
      refine ⟨σ.symm z, (fieldAutomorphism_mem_algebraicScalars_iff σ (σ.symm z)).1 ?_,
        σ.apply_symm_apply z⟩
      rwa [σ.apply_symm_apply]
  change ((Algebra.adjoin k U).toSubring).map σ.toRingHom = _
  rw [Algebra.adjoin_eq_ring_closure, RingHom.map_closure]
  change Subring.closure (σ '' (Set.range (algebraMap k F) ∪ U)) =
    Subring.closure (Set.range (algebraMap k F) ∪ U)
  rw [Set.image_union, hk, hU]

local notation "k₀" => WideE.AlgebraicComplex

local instance intrinsicScalarsClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The exponential coefficient ring in the value field is invariant under every field automorphism. -/
theorem exponentialValueRange_map_eq
    (E : Subalgebra k₀ ℂ) (hB : exponentialAlgebra ≤ E)
    (classify : ∀ x : E, IsUnit x ↔ WideE.IsAlgebraicScalarExp (x : ℂ))
    (σ : FractionRing E ≃+* FractionRing E)
    (hσ : ∀ x : (FractionRing E)ˣ,
      Units.map σ.toMonoidHom x ∈ Set.range (Units.map (algebraMap E (FractionRing E)).toMonoidHom) ↔
        x ∈ Set.range (Units.map (algebraMap E (FractionRing E)).toMonoidHom)) :
    let B := ((algebraMap E (FractionRing E)).comp (Subalgebra.inclusion hB).toRingHom).range
    B.map σ.toRingHom = B := by
  let F := FractionRing E
  letI : Algebra k₀ F := ((algebraMap E F).comp (algebraMap k₀ E)).toAlgebra
  let B := ((algebraMap E F).comp (Subalgebra.inclusion hB).toRingHom).range
  have h : (Algebra.adjoin k₀ (Set.range fun u : Eˣ => algebraMap E F (u : E))).toSubring = B :=
    congrArg Subalgebra.toSubring (fractionValueUnitAlgebra E hB classify)
  change B.map σ.toRingHom = B
  rw [← h]
  exact adjoin_unitValues_map_eq (k := k₀) (algebraMap E F) σ hσ

set_option synthInstance.maxHeartbeats 130000 in
theorem strictExponentialValueRange_map_eq
    (σ : FractionRing StrictEUnit.strictEValueSubring ≃+* FractionRing StrictEUnit.strictEValueSubring) :
    let B := ((algebraMap StrictEUnit.strictEValueSubring (FractionRing StrictEUnit.strictEValueSubring)).comp
      exponentialToStrict).range
    B.map σ.toRingHom = B :=
  exponentialValueRange_map_eq strictNumericalValueAlgebra exponentialAlgebra_le_strictNumerical
    WideE.isUnit_strictEValueSubring_iff_algebraicScalarExp σ (strictValueUnitImage_automorphism_iff σ)

set_option synthInstance.maxHeartbeats 130000 in
theorem wideExponentialValueRange_map_eq
    (σ : FractionRing WideE.valueSubring ≃+* FractionRing WideE.valueSubring) :
    let B := ((algebraMap WideE.valueSubring (FractionRing WideE.valueSubring)).comp
      exponentialToWide).range
    B.map σ.toRingHom = B :=
  exponentialValueRange_map_eq wideNumericalValueAlgebra exponentialAlgebra_le_wideNumerical
    WideE.isUnit_valueSubring_iff_algebraicScalarExp σ (wideValueUnitImage_automorphism_iff σ)

private theorem valueFractionScalarField_eq_closure
    {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
    {f : B →+* E} (hf : Function.Injective f) :
    (valueFractionScalarMap hf).fieldRange =
      Subfield.closure (Set.range ((algebraMap E (FractionRing E)).comp f)) := by
  let F := FractionRing E
  let g := valueFractionScalarMap hf
  let i := (algebraMap E F).comp f
  let C := Subfield.closure (Set.range i)
  have hC (a : B) : i a ∈ C := Subfield.subset_closure ⟨a, rfl⟩
  change g.fieldRange = C
  apply le_antisymm
  · intro z hz
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp hz
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj B⁰ y
    have he' : g y * i b = i a := by
      simpa only [g, i, map_mul, valueFractionScalarMap_algebraMap, RingHom.comp_apply] using congrArg g he
    have hi : Function.Injective i := (IsFractionRing.injective E F).comp hf
    have hb : i b ≠ 0 := (map_ne_zero_iff i hi).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    rw [(eq_div_iff hb).mpr he']
    exact C.div_mem (hC a) (hC b)
  · apply Subfield.closure_le.mpr
    rintro z ⟨b, rfl⟩
    exact RingHom.mem_fieldRange.mpr ⟨algebraMap B (FractionRing B) b, valueFractionScalarMap_algebraMap hf b⟩

private theorem valueFractionScalarField_map_eq
    {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
    {f : B →+* E} (hf : Function.Injective f) (σ : FractionRing E ≃+* FractionRing E)
    (h : let S := ((algebraMap E (FractionRing E)).comp f).range; S.map σ.toRingHom = S) :
    (valueFractionScalarMap hf).fieldRange.map σ.toRingHom = (valueFractionScalarMap hf).fieldRange := by
  let S := ((algebraMap E (FractionRing E)).comp f).range
  rw [valueFractionScalarField_eq_closure hf, RingHom.map_field_closure]
  change Subfield.closure (↑(S.map σ.toRingHom) : Set (FractionRing E)) = Subfield.closure (S : Set (FractionRing E))
  rw [h]

set_option synthInstance.maxHeartbeats 130000 in
/-- Every field automorphism preserves the embedded scalar fraction field in the strict case. -/
theorem strictExponentialFractionField_map_eq
    (σ : FractionRing StrictEUnit.strictEValueSubring ≃+* FractionRing StrictEUnit.strictEValueSubring) :
    (valueFractionScalarMap exponentialToStrict_injective).fieldRange.map σ.toRingHom =
      (valueFractionScalarMap exponentialToStrict_injective).fieldRange :=
  valueFractionScalarField_map_eq exponentialToStrict_injective σ (strictExponentialValueRange_map_eq σ)

set_option synthInstance.maxHeartbeats 130000 in
/-- Every field automorphism preserves the embedded scalar fraction field in the broad case. -/
theorem wideExponentialFractionField_map_eq
    (σ : FractionRing WideE.valueSubring ≃+* FractionRing WideE.valueSubring) :
    (valueFractionScalarMap exponentialToWide_injective).fieldRange.map σ.toRingHom =
      (valueFractionScalarMap exponentialToWide_injective).fieldRange :=
  valueFractionScalarField_map_eq exponentialToWide_injective σ (wideExponentialValueRange_map_eq σ)

end

end EValuesFactorization
