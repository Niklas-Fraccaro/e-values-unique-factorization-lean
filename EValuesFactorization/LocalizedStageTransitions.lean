import EValuesFactorization.LocalizationStageDenominators
import EValuesFactorization.SplitStageSmoothness
import Mathlib.RingTheory.Flat.Localization

/-! Smooth maps between the embedded finite-denominator stages. -/

namespace EValuesFactorization.LocalizedStageExhaustion

noncomputable section

open scoped BigOperators

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {M : Submonoid R} [IsLocalization M S]
  {V : ℕ → Subring R} (T : LocalizedStageExhaustion V M S)

/-- The finite stage inside the ambient localization. -/
abbrev stage (n : ℕ) := embeddedLocalizationStage (S := S) V T.denominator T.index n

/-- Product of the chosen denominators, in the stage containing them. -/
def denominatorProduct (n : ℕ) : V (T.index n) :=
  ∏ i : Fin n, (⟨T.denominator i, T.denominator_mem n i i.isLt⟩ : V (T.index n))

/-- The original numerator map gives the algebra structure on an embedded localized stage. -/
def numeratorAlgebra (n : ℕ) : Algebra (V (T.index n)) (T.stage n) :=
  (((algebraMap R S).comp (V (T.index n)).subtype).codRestrict (T.stage n)
    (fun a => Subring.subset_closure (Or.inl ⟨a, a.property, rfl⟩))).toAlgebra

/-- The embedded stage localizes its original stage with the original numerator map. -/
theorem isLocalizationAway (n : ℕ) :
    letI := T.numeratorAlgebra n
    IsLocalization.Away (T.denominatorProduct n) (T.stage n) := by
  letI := T.numeratorAlgebra n
  obtain ⟨e, he⟩ := T.model n
  let e' : Localization.Away (T.denominatorProduct n) ≃ₐ[V (T.index n)] T.stage n :=
    { e with commutes' := fun a => Subtype.ext (he a) }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (T.denominatorProduct n)) e'

/-- Noetherianity passes to the embedded principal localization. -/
theorem stage_isNoetherian (n : ℕ) [IsNoetherianRing (V (T.index n))] : IsNoetherianRing (T.stage n) := by
  letI := T.numeratorAlgebra n
  letI := T.isLocalizationAway n
  exact IsLocalization.isNoetherianRing (Submonoid.powers (T.denominatorProduct n)) (T.stage n) inferInstance

/-- Factoriality passes to the embedded principal localization. -/
theorem stage_isFactorial [IsDomain R] [IsDomain S] (n : ℕ)
    [UniqueFactorizationMonoid (V (T.index n))] : UniqueFactorizationMonoid (T.stage n) := by
  letI := T.numeratorAlgebra n
  letI := T.isLocalizationAway n
  exact uniqueFactorizationMonoid_of_isLocalization (Submonoid.powers (T.denominatorProduct n))

/-- Smoothness of the original inclusions gives smooth inclusions between the localized stages. -/
theorem transition_isSmooth (hV : Monotone V)
    (hSmooth : ∀ {i j : ℕ} (hij : i ≤ j),
      letI : Algebra (V i) (V j) := (Subring.inclusion (hV hij)).toAlgebra
      Algebra.Smooth (V i) (V j)) {m n : ℕ} (hmn : m ≤ n) :
    letI : Algebra (T.stage m) (T.stage n) := (Subring.inclusion (T.stage_mono hmn)).toAlgebra
    Algebra.Smooth (T.stage m) (T.stage n) := by
  let A := V (T.index m)
  let B := V (T.index n)
  let L := T.stage m
  let U := T.stage n
  let hij := T.index_mono hmn
  letI : Algebra A B := (Subring.inclusion (hV hij)).toAlgebra
  letI : Algebra B U := T.numeratorAlgebra n
  letI : Algebra A L := T.numeratorAlgebra m
  letI : Algebra L U := (Subring.inclusion (T.stage_mono hmn)).toAlgebra
  letI : Algebra A U := ((algebraMap B U).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A L U := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  letI : Algebra.Smooth A B := hSmooth hij
  letI := T.isLocalizationAway m
  letI := T.isLocalizationAway n
  exact smooth_of_away_localizations (T.denominatorProduct m) (T.denominatorProduct n)

/-- Flatness of the original inclusions descends to the embedded principal localizations. -/
theorem transition_isFlat (hV : Monotone V)
    (hFlat : ∀ {i j : ℕ} (hij : i ≤ j),
      letI : Algebra (V i) (V j) := (Subring.inclusion (hV hij)).toAlgebra
      Module.Flat (V i) (V j)) {m n : ℕ} (hmn : m ≤ n) :
    letI : Algebra (T.stage m) (T.stage n) := (Subring.inclusion (T.stage_mono hmn)).toAlgebra
    Module.Flat (T.stage m) (T.stage n) := by
  let A := V (T.index m)
  let B := V (T.index n)
  let L := T.stage m
  let U := T.stage n
  let hij := T.index_mono hmn
  letI : Algebra A B := (Subring.inclusion (hV hij)).toAlgebra
  letI : Algebra B U := T.numeratorAlgebra n
  letI : Algebra A L := T.numeratorAlgebra m
  letI : Algebra L U := (Subring.inclusion (T.stage_mono hmn)).toAlgebra
  letI : Algebra A U := ((algebraMap B U).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A B U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A L U := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  letI : Module.Flat A B := hFlat hij
  letI := T.isLocalizationAway m
  letI := T.isLocalizationAway n
  letI : Module.Flat B U := IsLocalization.flat U (Submonoid.powers (T.denominatorProduct n))
  exact (Module.flat_iff_of_isLocalization L (Submonoid.powers (T.denominatorProduct m)) U).mpr
    (Module.Flat.trans A B U)

/-- The ambient localization is flat over each localized stage. -/
theorem flat_overStage (hV : Monotone V)
    (hFlat : ∀ {i j : ℕ} (hij : i ≤ j),
      letI : Algebra (V i) (V j) := (Subring.inclusion (hV hij)).toAlgebra
      Module.Flat (V i) (V j)) (n : ℕ) : Module.Flat (T.stage n) S := by
  have hcover : (⨆ i, T.stage i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := T.cover x
    exact le_iSup T.stage i hi
  exact flat_of_subring_exhaustion T.stage T.stage_mono hcover n fun _ h =>
    T.transition_isFlat hV hFlat h

end

end EValuesFactorization.LocalizedStageExhaustion
