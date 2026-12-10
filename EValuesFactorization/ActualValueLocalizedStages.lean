import EValuesFactorization.ActualValueStageTower
import EValuesFactorization.HeightOneRamification
import EValuesFactorization.LocalizationStageDenominators

/-! Embedded finite-denominator stages in arbitrary localizations of both value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped BigOperators nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance localizedStagesCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1300000 in
/-- Localize the stages of the given chart using the same embeddings into the
value ring. -/
theorem FiniteValueStageTower.localizedExhaustion
    {A C I J : Type} [CommRing A] [Countable A] [Algebra k₀ A] [CommRing C] [Algebra k₀ C]
    {e : ValueStageChart k₀ B₀ A C J} {F : I → Subalgebra k₀ C}
    (T : FiniteValueStageTower e F)
    {S : Type} [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors A) :
    Nonempty (LocalizedStageExhaustion (fun n => (T.stage n).toSubring) M S) :=
  exists_localizedStageExhaustion _ T.stage_mono T.cover (IsLocalization.injective _ hM)

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 1300000 in
/-- The stages of a chosen value ring chart give principal-localization models
in any localization at nonzero denominators. -/
theorem HasActualValueStageTower.localizedExhaustion {A : Subalgebra k₀ ℂ} {hB : B₀ ≤ A}
    [Countable A] (h : HasActualValueStageTower A hB)
    {S : Type} [CommRing S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors A) :
    ∃ V : ℕ → Subring A, Monotone V ∧ (∀ x : A, ∃ n, x ∈ V n) ∧
      Nonempty (LocalizedStageExhaustion V M S) := by
  letI : Algebra B₀ A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ B₀ A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  exact ⟨fun n => (T.stage n).toSubring, T.stage_mono, T.cover, T.localizedExhaustion M hM⟩

/-- Every localization of the strict value ring at nonzero denominators is
exhausted by embedded localizations of its finite coordinate stages. -/
theorem strict_localizedValueStageExhaustion {S : Type} [CommRing S] [Algebra strictNumericalValueAlgebra S]
    (M : Submonoid strictNumericalValueAlgebra) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors strictNumericalValueAlgebra) :
    ∃ V : ℕ → Subring strictNumericalValueAlgebra,
      Monotone V ∧ (∀ x : strictNumericalValueAlgebra, ∃ n, x ∈ V n) ∧
      Nonempty (LocalizedStageExhaustion V M S) := by
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  exact strict_valueStageTower.localizedExhaustion M hM

/-- Every localization of the broad value ring at nonzero denominators is
exhausted by embedded localizations of its finite coordinate stages. -/
theorem wide_localizedValueStageExhaustion {S : Type} [CommRing S] [Algebra wideNumericalValueAlgebra S]
    (M : Submonoid wideNumericalValueAlgebra) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors wideNumericalValueAlgebra) :
    ∃ V : ℕ → Subring wideNumericalValueAlgebra,
      Monotone V ∧ (∀ x : wideNumericalValueAlgebra, ∃ n, x ∈ V n) ∧
      Nonempty (LocalizedStageExhaustion V M S) := by
  letI : Countable wideNumericalValueAlgebra := wideValueSubring_countable
  exact wide_valueStageTower.localizedExhaustion M hM

/-- The local rings at height-one primes of the embedded localized stages are
DVRs when the original stages are Noetherian and factorial. -/
theorem LocalizedStageExhaustion.isDVR_at_height_one
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S] {V : ℕ → Subring R}
    (T : LocalizedStageExhaustion V M S) (noetherian : ∀ n, IsNoetherianRing (V n))
    (factorial : ∀ n, UniqueFactorizationMonoid (V n)) (n : ℕ)
    (p : Ideal (embeddedLocalizationStage (S := S) V T.denominator T.index n))
    [p.IsPrime] (hp : p.height = 1) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  let A := V (T.index n)
  let Q := embeddedLocalizationStage (S := S) V T.denominator T.index n
  let u (i : Fin n) : A := ⟨T.denominator i, T.denominator_mem n i i.isLt⟩
  let f := ∏ i, u i
  let L := Localization.Away f
  obtain ⟨e, _⟩ := T.model n
  let eL : L ≃+* Q := e
  letI : IsNoetherianRing A := noetherian (T.index n)
  letI : UniqueFactorizationMonoid A := factorial (T.index n)
  letI : IsDomain L := Function.Injective.isDomain eL.toRingHom eL.injective
  letI : IsNoetherianRing L := IsLocalization.isNoetherianRing (Submonoid.powers f) L inferInstance
  letI : UniqueFactorizationMonoid L := uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers f)
  letI : IsNoetherianRing Q := isNoetherianRing_of_ringEquiv L eL
  letI : UniqueFactorizationMonoid Q := eL.toMulEquiv.uniqueFactorizationMonoid inferInstance
  exact EValuesFactorization.isDVR_at_height_one p hp

end

end EValuesFactorization
