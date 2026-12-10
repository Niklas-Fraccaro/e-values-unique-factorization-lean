import EValuesFactorization.ActualValueSplitStages
import EValuesFactorization.EmbeddedFractionStages
import EValuesFactorization.LocalizedStageTransitions
import EValuesFactorization.NormalStageUnion
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Smooth Noetherian stages and their embedded fraction fields for the normalization argument. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance normalizationStageField : Field k₀ := inferInstance
local instance normalizationStageCoefficientAlgebra : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- Localizing an actual value ring gives Noetherian factorial stages with smooth transitions.
The original localization is flat over each of these stages. -/
theorem HasActualValueStageTower.exists_smooth_localizedStages
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} [Countable A]
    (h : HasActualValueStageTower A hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors A) :
    ∃ (T : SplitValueStageExhaustion A) (W : LocalizedStageExhaustion T.stage M S),
      (∀ n, IsNoetherianRing (W.stage n)) ∧ (∀ n, UniqueFactorizationMonoid (W.stage n)) ∧
      (∀ (i j : ℕ) (hij : i ≤ j),
        letI : Algebra (W.stage i) (W.stage j) := (Subring.inclusion (W.stage_mono hij)).toAlgebra
        Algebra.Smooth (W.stage i) (W.stage j)) ∧ ∀ n, Module.Flat (W.stage n) S := by
  letI : Algebra exponentialAlgebra A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  let hS := V.factors.factor_smooth
  let U := T.splitExhaustion hF
  obtain ⟨W⟩ : Nonempty (LocalizedStageExhaustion U.stage M S) :=
    T.localizedExhaustion (S := S) M hM
  have hN (n : ℕ) : IsNoetherianRing (U.stage n) := by
    letI : Algebra.FiniteType k₀ (T.stage n) := T.stage_finiteType hF n
    exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage n)
  have hSmooth {i j : ℕ} (hij : i ≤ j) :
      letI : Algebra (U.stage i) (U.stage j) := (Subring.inclusion (U.monotone hij)).toAlgebra
      Algebra.Smooth (U.stage i) (U.stage j) :=
    smooth_subringInclusion_of_adjacent U.stage U.monotone (T.adjacent_smooth hF hS) hij
  have hFlat {i j : ℕ} (hij : i ≤ j) :
      letI : Algebra (U.stage i) (U.stage j) := (Subring.inclusion (U.monotone hij)).toAlgebra
      Module.Flat (U.stage i) (U.stage j) := (U.transition_faithfullyFlat i j hij).toFlat
  refine ⟨U, W, fun n => ?_, fun n => ?_, fun _ _ hij => ?_, fun n => ?_⟩
  · letI : IsNoetherianRing (U.stage (W.index n)) := hN _
    exact W.stage_isNoetherian n
  · letI : UniqueFactorizationMonoid (U.stage (W.index n)) := U.factorial _
    exact W.stage_isFactorial n
  · exact W.transition_isSmooth U.monotone (fun hij => hSmooth hij) hij
  · exact W.flat_overStage U.monotone (fun hij => hFlat hij) n

/-- The fraction fields of the actual localized stages contain a primitive field model of
every finite separable extension of the localized value field. -/
theorem HasActualValueStageTower.exists_localizedStage_fieldModel
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} [Countable A]
    (h : HasActualValueStageTower A hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors A) {L : Type} [Field L] [Algebra (FractionRing S) L]
    [FiniteDimensional (FractionRing S) L] [Algebra.IsSeparable (FractionRing S) L] :
    ∃ (T : SplitValueStageExhaustion A) (W : LocalizedStageExhaustion T.stage M S),
      let K := fun i => embeddedFractionStage (FractionRing S) (W.stage i)
      ∃ (x : L) (i : ℕ) (f : Polynomial (K i))
        (e : TensorProduct (K i) (FractionRing S) (AdjoinRoot f) ≃ₐ[FractionRing S] L),
        f.Monic ∧ Irreducible f ∧ f.map (K i).subtype = minpoly (FractionRing S) x ∧
          e (TensorProduct.tmul (K i) 1 (AdjoinRoot.root f)) = x := by
  obtain ⟨T, W, _, _, _, _⟩ := h.exists_smooth_localizedStages (S := S) M hM
  obtain ⟨x, i, f, e, hm, hi, heq, hx, _⟩ :=
    exists_stage_for_finite_field_extension (L := L) (FractionRing S) W.stage W.stage_mono W.cover
  exact ⟨T, W, x, i, f, e, hm, hi, heq, hx⟩

/-- Every localization of an actual value ring at nonzero denominators is integrally closed. -/
theorem HasActualValueStageTower.localization_isIntegrallyClosed
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} [Countable A]
    (h : HasActualValueStageTower A hB)
    {S : Type} [CommRing S] [IsDomain S] [Algebra A S] (M : Submonoid A) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors A) : IsIntegrallyClosed S := by
  obtain ⟨_, W, _, hUFD, _, _⟩ := h.exists_smooth_localizedStages (S := S) M hM
  exact isIntegrallyClosed_of_subring_exhaustion W.stage W.stage_mono W.cover fun i => by
    letI : UniqueFactorizationMonoid (W.stage i) := hUFD i
    exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end

end EValuesFactorization
