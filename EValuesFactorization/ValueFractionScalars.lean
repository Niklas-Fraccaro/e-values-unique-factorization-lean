import EValuesFactorization.Coefficients
import EValuesFactorization.LogIntegralValues
import EValuesFactorization.Main

/-! The coefficient field meets the full value ring in the coefficient ring. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped nonZeroDivisors TensorProduct

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
  {f : B →+* E} (hf : Injective f)

/-- The map of fraction fields obtained from an injective coefficient inclusion. -/
def valueFractionScalarMap : FractionRing B →+* FractionRing E :=
  IsFractionRing.lift (g := (algebraMap E (FractionRing E)).comp f)
    ((IsFractionRing.injective E (FractionRing E)).comp hf)

theorem valueFractionScalarMap_algebraMap (b : B) :
    valueFractionScalarMap hf (algebraMap B (FractionRing B) b) =
      algebraMap E (FractionRing E) (f b) := IsFractionRing.lift_algebraMap _ _

include hf in
/-- Clearing a scalar denominator reduces the field intersection to the
corresponding intersection property on the original rings. -/
theorem mem_coefficientRange_of_mem_fractionScalarRange (h : ScalarIntersection f)
    {x : E} (hx : algebraMap E (FractionRing E) x ∈ Set.range (valueFractionScalarMap hf)) :
    x ∈ Set.range f := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors B) y
  apply h x a b
  · exact mem_nonZeroDivisors_iff_ne_zero.mp b.property
  · apply IsFractionRing.injective E (FractionRing E)
    have h := congrArg (valueFractionScalarMap hf) hb
    rw [map_mul, hy, valueFractionScalarMap_algebraMap, valueFractionScalarMap_algebraMap] at h
    rw [map_mul, mul_comm]
    exact h

include hf in
/-- The coefficient field and value ring intersect in the coefficient ring inside
the fraction field of the value ring. -/
theorem fractionValueScalarIntersection (h : ScalarIntersection f) :
    (algebraMap E (FractionRing E)).range ⊓ (valueFractionScalarMap hf).range =
      ((algebraMap E (FractionRing E)).comp f).range := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨b, hb⟩ := mem_coefficientRange_of_mem_fractionScalarRange hf h (x := x) hx
    exact ⟨b, congrArg (algebraMap E (FractionRing E)) hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨⟨f b, rfl⟩, ⟨algebraMap B (FractionRing B) b, valueFractionScalarMap_algebraMap hf b⟩⟩

/-- The strict exponential coefficient ring is a proper subring of the strict value ring. -/
theorem exponentialAlgebra_lt_strictValues :
    exponentialAlgebra.toSubring < StrictEUnit.strictEValueSubring := by
  refine lt_of_le_of_ne exponentialAlgebra_le_strict ?_
  intro h
  apply logIntegral_value_not_mem_exponentialAlgebra
  change logIntegral 1 ∈ exponentialAlgebra.toSubring
  rw [h]
  exact logIntegral_value_mem_strictValues

/-- The broad exponential coefficient ring is a proper subring of the broad value ring. -/
theorem exponentialAlgebra_lt_wideValues :
    exponentialAlgebra.toSubring < WideE.valueSubring := by
  refine lt_of_le_of_ne exponentialAlgebra_le_wide ?_
  intro h
  apply logIntegral_value_not_mem_exponentialAlgebra
  change logIntegral 1 ∈ exponentialAlgebra.toSubring
  rw [h]
  exact logIntegral_value_mem_wideValues

end

end EValuesFactorization
