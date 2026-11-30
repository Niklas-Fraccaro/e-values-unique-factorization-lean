import EValuesFactorization.LocalizedUnits
import EValuesFactorization.Main
import EValuesFactorization.NonFactorial
import EValuesFactorization.RittLaurent

/-! Theorem 2 for the actual value rings, conditional on the two geometric
inputs: the tensor decomposition and factoriality of the scalar localization. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance valueTensorCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra
local instance valueTensorCoefficientModule : Module k₀ B₀ := exponentialAlgebra.algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
private theorem factorization_and_primality_of_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k₀ C] {E : Type*} [CommRing E] [IsDomain E] [Algebra B₀ E]
    [IsDomain (Localization (scalarDenominators (algebraMap B₀ E)))]
    [UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B₀ E)))]
    (hf : Function.Injective (algebraMap B₀ E)) (e : (B₀ ⊗[k₀] C) ≃ₐ[B₀] E)
    (hunit : ∀ x : E, IsUnit x → ∃ a : B₀, algebraMap B₀ E a = x) :
    (∀ x : FactorClasses E, ∃! s, IsMixedFactorization
      (liftSimpleClass (algebraMap B₀ E) SimpleClassOnLine) x s) ∧
    (∀ x : E, Irreducible x → Prime x) := by
  letI : IsDomain C := isDomain_of_tensorDecomposition_right e
  let f : B₀ →+* E := algebraMap B₀ E
  let c : Content f := content_of_tensorDecomposition e exponentialTensorContent_of_isDomain
  have hi : ScalarIntersection f := scalarIntersection_of_tensorDecomposition e
  have hu : LocalizedScalarUnits f :=
    localizedScalarUnits_of_content c hf (reflectsScalarDivisibility f hf hi) hunit
  exact ⟨fun x => existsUnique_mixedFactorization_of_localization hf c hi hu SimpleClassOnLine ritt_existsUnique x,
    fun _ hx => prime_of_irreducible_of_factorEquiv (factorEquiv_of_localization hf c hi hu)
      (fun _ => prime_of_irreducible_in_exponentialAlgebra) hx⟩

local notation "Eₛ" => StrictEUnit.strictEValueSubring
local notation "E𝓌" => WideE.valueSubring

local instance strictValueTensorAlgebra : Algebra B₀ Eₛ := exponentialToStrict.toAlgebra
local instance wideValueTensorAlgebra : Algebra B₀ E𝓌 := exponentialToWide.toAlgebra

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
/-- Theorem 2 for strict E-values once the geometric tensor decomposition and
the factoriality of the localization are supplied. -/
theorem strict_factorization_of_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k₀ C] [UniqueFactorizationMonoid StrictLocalizedValues]
    (e : (B₀ ⊗[k₀] C) ≃ₐ[B₀] Eₛ) :
    (∀ x : FactorClasses Eₛ, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToStrict SimpleClassOnLine) x s) ∧
    (∀ x : Eₛ, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid Eₛ := by
  letI : IsDomain (Localization (scalarDenominators (algebraMap B₀ Eₛ))) :=
    inferInstanceAs (IsDomain StrictLocalizedValues)
  letI : UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B₀ Eₛ))) :=
    inferInstanceAs (UniqueFactorizationMonoid StrictLocalizedValues)
  obtain ⟨hf, hp⟩ := factorization_and_primality_of_tensorDecomposition
    exponentialToStrict_injective e strict_unit_mem_scalarImage
  exact ⟨hf, hp, strict_not_uniqueFactorizationMonoid⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
/-- The same conclusion for broad E-values under the two geometric inputs. -/
theorem wide_factorization_of_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k₀ C] [UniqueFactorizationMonoid WideLocalizedValues]
    (e : (B₀ ⊗[k₀] C) ≃ₐ[B₀] E𝓌) :
    (∀ x : FactorClasses E𝓌, ∃! s, IsMixedFactorization
      (liftSimpleClass exponentialToWide SimpleClassOnLine) x s) ∧
    (∀ x : E𝓌, Irreducible x → Prime x) ∧ ¬ UniqueFactorizationMonoid E𝓌 := by
  letI : IsDomain (Localization (scalarDenominators (algebraMap B₀ E𝓌))) :=
    inferInstanceAs (IsDomain WideLocalizedValues)
  letI : UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B₀ E𝓌))) :=
    inferInstanceAs (UniqueFactorizationMonoid WideLocalizedValues)
  obtain ⟨hf, hp⟩ := factorization_and_primality_of_tensorDecomposition
    exponentialToWide_injective e wide_unit_mem_scalarImage
  exact ⟨hf, hp, wide_not_uniqueFactorizationMonoid⟩

end

end EValuesFactorization
