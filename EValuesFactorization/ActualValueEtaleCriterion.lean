import EValuesFactorization.ActualValueRamification
import EValuesFactorization.NormalizationStageExhaustion

/-! The height-one criterion for actual localizations, with purity required only on smooth finite stages. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance etaleStageField : Field k₀ := inferInstance
local instance etaleStageClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance etaleStageScalars : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- Purity on the smooth domains over the coefficient field of the value rings. -/
def SmoothValueStageHeightOnePurity : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra k₀ R] [Algebra.Smooth k₀ R],
    HeightOnePurityForFiniteNormalDomains R

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 155000 in
private theorem FiniteValueStageTower.normalization_etale_iff_heightOne_of_purity
    {E C I J : Type} [CommRing E] [IsDomain E] [CharZero E] [Countable E] [Algebra k₀ E]
    [CommRing C] [Algebra k₀ C]
    {e : ValueStageChart k₀ exponentialAlgebra E C J} {F : I → Subalgebra k₀ C}
    (T : FiniteValueStageTower e F) (hF : ∀ i, GeometricallyFactorial k₀ (F i))
    (hSmooth : ∀ i, Algebra.Smooth k₀ (F i)) (hPurity : SmoothValueStageHeightOnePurity)
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L] [Algebra S L]
    [IsScalarTower S (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] [Algebra.IsSeparable (FractionRing S) L] :
    Algebra.Etale S (integralClosure S L) ↔ ∀ Q : PrimeSpectrum (integralClosure S L),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt S Q.asIdeal := by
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
  refine normalization_etale_iff_heightOne_of_flat_exhaustion (L := L)
    W.stage W.stage_mono W.cover hNoeth hFactorial
    (W.flat_overStage U.monotone (fun hab => hflat hab))
    (fun hij => W.transition_isFlat U.monotone (fun hab => hflat hab) hij) ?_ ?_
  · intro i j hij N _ _ _ _ hinj
    letI : Algebra (W.stage i) (W.stage j) := (Subring.inclusion (W.stage_mono hij)).toAlgebra
    change ∀ [IsDomain (N ⊗[W.stage i] W.stage j)], IsIntegrallyClosed (N ⊗[W.stage i] W.stage j)
    intro _
    exact T.isIntegrallyClosed_localizedStage_baseChange hF hM W hij (N := N) hinj
  · intro i
    let A := U.stage (W.index i)
    let B := W.stage i
    letI : Algebra k₀ A := (T.stage (W.index i)).algebra
    letI : Algebra A B := W.numeratorAlgebra i
    letI : Algebra k₀ B := ((algebraMap A B).comp (algebraMap k₀ A)).toAlgebra
    letI : IsScalarTower k₀ A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra.Smooth k₀ A := T.stage_smooth hSmooth _
    letI : IsLocalization.Away (W.denominatorProduct i) B := W.isLocalizationAway i
    letI : Algebra.Etale A B := Algebra.Etale.of_isLocalization_Away (W.denominatorProduct i)
    letI : Algebra.Smooth A B := ⟨inferInstance, inferInstance⟩
    letI : Algebra.Smooth k₀ B := Algebra.Smooth.comp k₀ A B
    exact hPurity B

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- For either actual value ring, finite-stage purity gives the height-one criterion
over every localization at nonzero denominators. -/
theorem HasActualValueStageTower.normalization_etale_iff_heightOne_of_purity
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E]
    (h : HasActualValueStageTower E hB) (hPurity : SmoothValueStageHeightOnePurity)
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    Algebra.Etale S (integralClosure S L) ↔ ∀ Q : PrimeSpectrum (integralClosure S L),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt S Q.asIdeal := by
  letI : Algebra exponentialAlgebra E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective _ hM)
  letI : CharZero (FractionRing S) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S))
  letI : Algebra.IsSeparable (FractionRing S) L := Algebra.IsSeparable.of_integral (FractionRing S) L
  letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
  letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  exact T.normalization_etale_iff_heightOne_of_purity V.factors.factor_geometricallyFactorial
    V.factors.factor_smooth hPurity hM

/-- Under purity for smooth finite stages, the finite normalization is étale
exactly when the normalized index at each pair above height one is one. -/
theorem HasActualValueStageTower.normalization_etale_iff_indices_one_of_purity
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} [Countable E]
    (h : HasActualValueStageTower E hB) (hPurity : SmoothValueStageHeightOnePurity)
    {S : Type} [CommRing S] [IsDomain S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] :
    letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
    letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Module.Finite S (integralClosure S L) := (h.normalization_finite_finitelyPresented hM).1
    Algebra.Etale S (integralClosure S L) ↔ h.NormalizationIndicesOne (S := S) (M := M) (L := L) := by
  letI : Algebra S L := ((algebraMap (FractionRing S) L).comp (algebraMap S (FractionRing S))).toAlgebra
  letI : IsScalarTower S (FractionRing S) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite S (integralClosure S L) := (h.normalization_finite_finitelyPresented hM).1
  exact (h.normalization_etale_iff_heightOne_of_purity (S := S) (L := L) hPurity hM).trans
    (h.normalization_heightOne_unramified_iff_indices_one (S := S) (L := L) hM)

end

end EValuesFactorization
