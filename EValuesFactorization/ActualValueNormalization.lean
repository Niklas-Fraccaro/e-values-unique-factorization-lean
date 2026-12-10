import EValuesFactorization.ActualLocalizedStageNormality
import EValuesFactorization.ActualValueDVR
import EValuesFactorization.HeightOneFiniteExtension
import EValuesFactorization.NormalizationStageExhaustion

/-! Finite and finitely presented normalizations of arbitrary localizations of the value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance valueNormalizationField : Field k₀ := inferInstance
local instance valueNormalizationClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance valueNormalizationScalars : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The finite normal model descends to one localized coordinate stage and base changes
to the normalization of the whole localization. -/
theorem FiniteValueStageTower.exists_normalizationModel
    {E C I J : Type} [CommRing E] [IsDomain E] [CharZero E] [Countable E] [Algebra k₀ E]
    [CommRing C] [Algebra k₀ C]
    {e : ValueStageChart k₀ exponentialAlgebra E C J} {F : I → Subalgebra k₀ C}
    (T : FiniteValueStageTower e F) (hF : ∀ i, GeometricallyFactorial k₀ (F i))
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L] [Algebra S L]
    [IsScalarTower S (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] [Algebra.IsSeparable (FractionRing S) L] :
    (∃ (W : LocalizedStageExhaustion (T.splitExhaustion hF).stage M S) (i : ℕ),
      let A := W.stage i
      let K := embeddedFractionStage (FractionRing S) A
      ∃ (f : Polynomial K), f.Monic ∧ Irreducible f ∧
        letI : Algebra A (AdjoinRoot f) := ((algebraMap K (AdjoinRoot f)).comp (algebraMap A K)).toAlgebra
        Nonempty (S ⊗[A] integralClosure A (AdjoinRoot f) ≃ₐ[S] integralClosure S L)) ∧
    Module.Finite S (integralClosure S L) ∧ Algebra.FinitePresentation S (integralClosure S L) := by
  letI : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective _ hM)
  let U := T.splitExhaustion hF
  obtain ⟨W⟩ : Nonempty (LocalizedStageExhaustion U.stage M S) :=
    T.localizedExhaustion (S := S) M hM
  have hNoeth (i : ℕ) : IsNoetherianRing (W.stage i) := by
    letI : IsNoetherianRing (U.stage (W.index i)) := by
      letI : Algebra.FiniteType k₀ (T.stage (W.index i)) := T.stage_finiteType hF _
      exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage (W.index i))
    exact W.stage_isNoetherian i
  have hFactorial (i : ℕ) : UniqueFactorizationMonoid (W.stage i) := by
    letI : UniqueFactorizationMonoid (U.stage (W.index i)) := U.factorial _
    exact W.stage_isFactorial i
  have hflat {a b : ℕ} (hab : a ≤ b) :
      letI : Algebra (U.stage a) (U.stage b) := (Subring.inclusion (U.monotone hab)).toAlgebra
      Module.Flat (U.stage a) (U.stage b) := (U.transition_faithfullyFlat a b hab).toFlat
  obtain ⟨⟨i, f, hm, hi, he⟩, hfin⟩ :=
    exists_normalizationModel_of_flat_exhaustion (L := L) W.stage W.stage_mono W.cover hNoeth hFactorial
      (W.flat_overStage U.monotone (fun hab => hflat hab))
      (fun hij => W.transition_isFlat U.monotone (fun hab => hflat hab) hij)
      (by
        intro i j hij N _ _ _ _ hinj
        letI : Algebra (W.stage i) (W.stage j) := (Subring.inclusion (W.stage_mono hij)).toAlgebra
        change ∀ [IsDomain (N ⊗[W.stage i] W.stage j)], IsIntegrallyClosed (N ⊗[W.stage i] W.stage j)
        intro _
        exact T.isIntegrallyClosed_localizedStage_baseChange hF hM W hij (N := N) hinj)
  exact ⟨⟨W, i, f, hm, hi, he⟩, hfin⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The normalization in any finite extension of a localized value field is finite
and finitely presented over the localized value ring. -/
theorem HasActualValueStageTower.normalization_finite_finitelyPresented
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    Module.Finite S (integralClosure S L) ∧ Algebra.FinitePresentation S (integralClosure S L) := by
  letI : Algebra exponentialAlgebra E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective _ hM)
  letI : CharZero (FractionRing S) := charZero_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S))
  letI : Algebra.IsSeparable (FractionRing S) L := Algebra.IsSeparable.of_integral (FractionRing S) L
  letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
  letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  exact (T.exists_normalizationModel V.factors.factor_geometricallyFactorial hM (L := L)).2

set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Upper local rings above height-one primes of a localized value ring are DVRs. -/
theorem HasActualValueStageTower.normalization_isDVR_liesOver
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] (p : Ideal S) [p.IsPrime] (hp : p.height = 1) :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    ∀ (q : Ideal (integralClosure S L)) [q.IsPrime] [q.LiesOver p],
      IsDiscreteValuationRing (Localization.AtPrime q) := by
  letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
  letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite S (integralClosure S L) := (h.normalization_finite_finitelyPresented hM (L := L)).1
  letI : IsDiscreteValuationRing (Localization.AtPrime p) := h.localization_isDVR_at_height_one M p hp
  change ∀ (q : Ideal (integralClosure S L)) [q.IsPrime] [q.LiesOver p],
    IsDiscreteValuationRing (Localization.AtPrime q)
  intro q _ _
  exact EValuesFactorization.normalization_isDVR_liesOver (K := FractionRing S) p q hp

set_option synthInstance.maxHeartbeats 130000 in
/-- Finite presentation and finiteness of the normalization of a localized strict value ring. -/
theorem strictValueNormalization_finite_finitelyPresented
    {S : Type} [CommRing S] [IsDomain S] [Algebra strictNumericalValueAlgebra S]
    {M : Submonoid strictNumericalValueAlgebra} [IsLocalization M S] (hM : M ≤ strictNumericalValueAlgebra⁰)
    {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    Module.Finite S (integralClosure S L) ∧ Algebra.FinitePresentation S (integralClosure S L) := by
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  exact strict_valueStageTower.normalization_finite_finitelyPresented hM

set_option synthInstance.maxHeartbeats 130000 in
/-- Finite presentation and finiteness of the normalization of a localized broad value ring. -/
theorem wideValueNormalization_finite_finitelyPresented
    {S : Type} [CommRing S] [IsDomain S] [Algebra wideNumericalValueAlgebra S]
    {M : Submonoid wideNumericalValueAlgebra} [IsLocalization M S] (hM : M ≤ wideNumericalValueAlgebra⁰)
    {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    Module.Finite S (integralClosure S L) ∧ Algebra.FinitePresentation S (integralClosure S L) := by
  letI : Countable wideNumericalValueAlgebra := wideValueSubring_countable
  exact wide_valueStageTower.normalization_finite_finitelyPresented hM

end

end EValuesFactorization
