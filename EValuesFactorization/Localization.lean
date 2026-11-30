import EValuesFactorization.Content
import Mathlib.RingTheory.Localization.FractionRing

/-! Fraction-ring hypotheses for the content descent. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

/-- Denominators for localization at the nonzero image of the coefficient ring. -/
def scalarDenominators {B E : Type*} [CommRing B] [CommRing E] (f : B →+* E) : Submonoid E :=
  B⁰.map f.toMonoidHom

theorem scalarDenominators_le_nonZeroDivisors {B E : Type*}
    [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
    {f : B →+* E} (hf : Function.Injective f) :
    scalarDenominators f ≤ nonZeroDivisors E := by
  rintro _ ⟨b, hb, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp hb (hf (h.trans (map_zero f).symm)))

section ScalarField

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E]
  (f : B →+* E)

omit [IsDomain B] in
private theorem denominator_unit (b : B⁰) :
    IsUnit (algebraMap E (Localization (scalarDenominators f)) (f b)) :=
  IsLocalization.map_units (M := scalarDenominators f) _ ⟨f b, ⟨b, b.property, rfl⟩⟩

/-- The natural image of the fraction field of the coefficient ring in the localization. -/
noncomputable def scalarFieldMap : FractionRing B →+* Localization (scalarDenominators f) :=
  IsLocalization.lift (M := B⁰)
    (g := (algebraMap E (Localization (scalarDenominators f))).comp f)
    (denominator_unit f)

omit [IsDomain B] in
@[simp] theorem scalarFieldMap_algebraMap (b : B) :
    scalarFieldMap f (algebraMap B (FractionRing B) b) =
      algebraMap E (Localization (scalarDenominators f)) (f b) :=
  IsLocalization.lift_eq (denominator_unit f) b

end ScalarField

section

variable {B E L K : Type*}
  [CommRing B] [IsDomain B] [CommRing E] [IsDomain E] [CommRing L] [IsDomain L]
  [Field K] [Algebra B K] [IsFractionRing B K]

omit [IsDomain B] [IsDomain E] in
/-- Express the scalar intersection condition by clearing one nonzero scalar denominator. -/
theorem reflectsScalarDivisibility (f : B →+* E) (hf : Function.Injective f)
    (h : ∀ (x : E) (a b : B), b ≠ 0 → f b * x = f a → ∃ c : B, f c = x) :
    ∀ a b : B, f a ∣ f b → a ∣ b := by
  intro a b hd
  obtain ⟨x, hx⟩ := hd
  by_cases ha : a = 0
  · have hb : b = 0 := hf (by rw [hx, ha, map_zero, zero_mul])
    simp [hb]
  · obtain ⟨c, hc⟩ := h x b a ha hx.symm
    exact ⟨c, hf (by rw [hx, map_mul, hc])⟩

variable (f : B →+* E) [Algebra E L]
  [IsLocalization (scalarDenominators f) L]

omit [IsDomain L] in
/-- Construct the denominator and unit data for (5) from a localization and its scalar field. -/
theorem scalarLocalization_of_isLocalization (hf : Function.Injective f) (i : K →+* L)
    (hi : ∀ b : B, i (algebraMap B K b) = algebraMap E L (f b))
    (hunit : ∀ u : L, IsUnit u → ∃ k : K, i k = u) :
    ScalarLocalization f (algebraMap E L) := by
  refine ⟨IsLocalization.injective L (scalarDenominators_le_nonZeroDivisors hf), ?_, ?_, ?_⟩
  · intro b hb
    exact IsLocalization.map_units (M := scalarDenominators f) L
      ⟨f b, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb, rfl⟩⟩
  · intro z
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (scalarDenominators f) z
    obtain ⟨b, hb, hbs⟩ := s.property
    exact ⟨b, x, mem_nonZeroDivisors_iff_ne_zero.mp hb, hbs.symm ▸ hx⟩
  · intro u hu
    obtain ⟨k, rfl⟩ := hunit u hu
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj B⁰ k
    refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp b.property, ?_⟩
    simpa only [map_mul, hi] using congrArg i hab

end
end EValuesFactorization
