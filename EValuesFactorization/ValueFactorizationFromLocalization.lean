import EValuesFactorization.ValueTensorFactorization
import EValuesFactorization.WidePVCharacterTensor

/-! The character splitting removes the tensor hypothesis from the factorization
and primality statements for the actual value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local notation "Eₛ" => StrictEUnit.strictEValueSubring
local notation "E𝓌" => WideE.valueSubring

local instance : Algebra k₀ B := exponentialAlgebra.algebra
local instance : Module k₀ B := exponentialAlgebra.algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
private theorem scalarLocalization_isUnit_iff_of_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k₀ C]
    {E : Type*} [CommRing E] [IsDomain E] [Algebra B E]
    (hf : Function.Injective (algebraMap B E))
    (e : (B ⊗[k₀] C) ≃ₐ[B] E)
    (hunit : ∀ x : E, IsUnit x → ∃ a : B, algebraMap B E a = x)
    (x : Localization (scalarDenominators (algebraMap B E))) :
    IsUnit x ↔ ∃ a : FractionRing B, a ≠ 0 ∧ scalarFieldMap (algebraMap B E) a = x := by
  letI : IsDomain C := isDomain_of_tensorDecomposition_right e
  let f : B →+* E := algebraMap B E
  letI : IsDomain (Localization (scalarDenominators f)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (scalarDenominators_le_nonZeroDivisors hf)
  let c : Content f := content_of_tensorDecomposition e exponentialTensorContent_of_isDomain
  have hr := reflectsScalarDivisibility f hf (scalarIntersection_of_tensorDecomposition e)
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := localizedScalarUnits_of_content c hf hr hunit x hx
    exact ⟨a, fun ha => hx.ne_zero (by rw [ha, map_zero]), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (isUnit_iff_ne_zero.mpr ha).map (scalarFieldMap f)

local instance : Algebra B Eₛ := exponentialToStrict.toAlgebra
local instance : Algebra B E𝓌 := exponentialToWide.toAlgebra

/-- The units of the strict scalar localization are exactly the nonzero scalars. -/
theorem isUnit_strictLocalizedValues_iff (x : StrictLocalizedValues) :
    IsUnit x ↔ ∃ a : FractionRing B, a ≠ 0 ∧ scalarFieldMap exponentialToStrict a = x := by
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_strictValueCharacterTensor
  letI : CommRing C := ring
  letI : Algebra k₀ C := coeff
  exact scalarLocalization_isUnit_iff_of_tensorDecomposition (C := C)
    exponentialToStrict_injective e strict_unit_mem_scalarImage x

/-- The units of the broad scalar localization are exactly the nonzero scalars. -/
theorem isUnit_wideLocalizedValues_iff (x : WideLocalizedValues) :
    IsUnit x ↔ ∃ a : FractionRing B, a ≠ 0 ∧ scalarFieldMap exponentialToWide a = x := by
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_wideValueCharacterTensor
  letI : CommRing C := ring
  letI : Algebra k₀ C := coeff
  exact scalarLocalization_isUnit_iff_of_tensorDecomposition (C := C)
    exponentialToWide_injective e wide_unit_mem_scalarImage x

/-- The strict factorization and primality conclusions follow from factoriality
of the strict scalar localization. -/
theorem strict_factorization_of_factorialLocalization
    [UniqueFactorizationMonoid StrictLocalizedValues] :
    (∀ x : FactorClasses Eₛ, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToStrict SimpleClassOnLine) x s) ∧
    (∀ x : Eₛ, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid Eₛ := by
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_strictValueCharacterTensor
  letI : CommRing C := ring
  letI : Algebra k₀ C := coeff
  exact strict_factorization_of_tensorDecomposition e

/-- The broad factorization and primality conclusions follow from factoriality
of the broad scalar localization. -/
theorem wide_factorization_of_factorialLocalization
    [UniqueFactorizationMonoid WideLocalizedValues] :
    (∀ x : FactorClasses E𝓌, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToWide SimpleClassOnLine) x s) ∧
    (∀ x : E𝓌, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid E𝓌 := by
  obtain ⟨C, ring, coeff, ⟨e⟩⟩ := exists_wideValueCharacterTensor
  letI : CommRing C := ring
  letI : Algebra k₀ C := coeff
  exact wide_factorization_of_tensorDecomposition e

end

end EValuesFactorization
