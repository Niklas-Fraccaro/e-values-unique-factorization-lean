import EValuesFactorization.ValueFractionScalars
import EValuesFactorization.LaurentValueConjugates

/-! The conjugate-intersection conclusion for the fraction fields of the actual rings. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped nonZeroDivisors

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
  {f : B →+* E} (hf : Injective f)

local notation "F" => FractionRing E
local notation "K" => FractionRing B
local notation "E₀" => RingHom.range (algebraMap E F)
local notation "B₀" => RingHom.range (RingHom.comp (algebraMap E F) f)

/-- Laurent containment gives generators of the whole fraction field. -/
theorem adjoin_eq_top_of_fractionRange_le_coordinateLaurent
    {L : Type*} [Field L] [Algebra L F] {ι : Type*} (x : ι → F)
    (hE : E₀ ≤ coordinateLaurentSubring («K» := L) x) :
    IntermediateField.adjoin L (Set.range x) = ⊤ := by
  let D := IntermediateField.adjoin L (Set.range x)
  have hD : coordinateLaurentSubring («K» := L) x ≤ D.toSubalgebra.toSubring := by
    apply Subring.closure_le.mpr
    rintro a (⟨c, rfl⟩ | (⟨i, rfl⟩ | ⟨i, rfl⟩))
    · exact D.algebraMap_mem c
    · exact IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
    · exact D.inv_mem (IntermediateField.subset_adjoin L _ ⟨i, rfl⟩)
  apply top_unique
  intro a _
  obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.surj (nonZeroDivisors E) a
  have hq : algebraMap E F (q : E) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective E F).ne (mem_nonZeroDivisors_iff_ne_zero.mp q.property)
  have hrep := (eq_div_iff hq).mpr h
  rw [hrep]
  exact D.div_mem (hD (hE ⟨p, rfl⟩)) (hD (hE ⟨q, rfl⟩))

/-- The Laurent coordinate description identifies the intersection of the conjugate
value rings inside their fraction field. -/
theorem iInf_fractionValueConjugates_eq
    (scalar : ScalarIntersection f) {ι : Type*} (x : ι → F) :
    letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
    AlgebraicIndependent K x →
    E₀ ≤ coordinateLaurentSubring («K» := K) x →
    (⨅ σ : F ≃ₐ[K] F, (E₀).map σ.toRingEquiv.toRingHom) = B₀ := by
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  intro hx hE
  have hgen : IntermediateField.adjoin K (Set.range x) = ⊤ :=
    adjoin_eq_top_of_fractionRange_le_coordinateLaurent x hE
  apply iInf_valueConjugates_eq_of_transcendenceCoordinates B₀ E₀ ?_ ?_ ?_ x hx hgen hE
  · rintro _ ⟨b, rfl⟩
    exact ⟨f b, rfl⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨algebraMap B K b, valueFractionScalarMap_algebraMap hf b⟩
  · rintro _ ⟨a, rfl⟩ h
    obtain ⟨b, rfl⟩ := mem_coefficientRange_of_mem_fractionScalarRange hf scalar h
    exact ⟨b, rfl⟩

/-- A proper coefficient image ensures that some field automorphism moves the original ring. -/
theorem exists_fractionValueConjugate_ne
    (hproper : ¬ Surjective f) :
    letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
    (⨅ σ : F ≃ₐ[K] F, (E₀).map σ.toRingEquiv.toRingHom) = B₀ →
    ∃ σ : F ≃ₐ[K] F, (E₀).map σ.toRingEquiv.toRingHom ≠ E₀ := by
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  intro hInf
  apply exists_conjugate_ne_of_iInf_eq ?_ hInf
  intro h
  apply hproper
  intro a
  have ha : algebraMap E F a ∈ E₀ := ⟨a, rfl⟩
  rw [← h] at ha
  obtain ⟨b, hb⟩ := ha
  exact ⟨b, IsFractionRing.injective E F hb⟩

end

end EValuesFactorization
