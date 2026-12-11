import EValuesFactorization.EmbeddedTensorNormalizationStages
import EValuesFactorization.NormalizationEtaleCriterion
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Applying codimension-one descent to the embedded stages of a finite tensor model. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

/-- Purity for finite normal domain extensions with the original injective scalar map. -/
def HeightOnePurityForFiniteNormalDomains (R : Type) [CommRing R] : Prop :=
  ∀ (D : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra R D] [Module.Finite R D],
    Function.Injective (algebraMap R D) → FiniteStageHeightOnePurity R D

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- For a finite tensor model over a flat exhaustion, the embedded stages give the
unramifiedness criterion once purity is available over the lower stages. -/
theorem etale_iff_heightOne_of_embeddedTensorStages
    {R C D : Type} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing C] [IsDomain C] [CommRing D] [IsDomain D]
    {A : Subring R} [Algebra A C] [Module.Finite A C] [Algebra R D]
    (hC : Function.Injective (algebraMap A C)) (e : R ⊗[A] C ≃ₐ[R] D)
    (B : ℕ → Subring R) (hA : ∀ i, A ≤ B i) (hB : Monotone B)
    (hCover : ∀ r : R, ∃ i, r ∈ B i)
    (hNoeth : ∀ i, IsNoetherianRing (B i))
    (hFlat : ∀ i : ℕ, letI : Algebra A (B i) := (Subring.inclusion (hA i)).toAlgebra
      Module.Flat A (B i))
    (hTransitionFlat : ∀ {i j : ℕ} (h : i ≤ j),
      letI : Algebra (B i) (B j) := (Subring.inclusion (hB h)).toAlgebra
      Module.Flat (B i) (B j))
    (hNormal : ∀ i : ℕ,
      letI : Algebra A (B i) := (Subring.inclusion (hA i)).toAlgebra
      ∀ [IsDomain ((B i) ⊗[A] C)], IsIntegrallyClosed ((B i) ⊗[A] C))
    [Module.Flat (B 0) R]
    (hPurity : ∀ i, HeightOnePurityForFiniteNormalDomains (B i)) :
    Algebra.Etale R D ↔ ∀ Q : PrimeSpectrum D, Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal := by
  let U (i : ℕ) := embeddedTensorStage e (B i) (hA i)
  letI (i : ℕ) : Algebra (B i) (U i) := embeddedTensorStageAlgebra e _ _
  letI (i : ℕ) : Algebra A (B i) := (Subring.inclusion (hA i)).toAlgebra
  have hU : Monotone U := fun _ _ hij => embeddedTensorStage_mono e (hB hij)
  have hInj (i : ℕ) : Function.Injective (embeddedTensorStageMap e (B i) (hA i)) := by
    letI : Module.Flat A (B i) := hFlat i
    exact embeddedTensorStageMap_injective e hC (B i) (hA i)
  let eStage (i : ℕ) := embeddedTensorStageEquiv e (B i) (hA i) (hInj i)
  have hScalars (i : ℕ) : Function.Injective (algebraMap (B i) (U i)) := by
    letI : Module.Flat A (B i) := hFlat i
    change Function.Injective (fun x => eStage i (x ⊗ₜ[A] (1 : C)))
    exact (eStage i).injective.comp (Algebra.TensorProduct.includeLeft_injective
      (R := A) (S := B i) (A := B i) (B := C) hC)
  letI (i : ℕ) : Module.Finite (B i) (U i) :=
    Module.Finite.of_surjective (eStage i).toLinearMap (eStage i).surjective
  letI (i : ℕ) : IsNoetherianRing (U i) := by
    letI := hNoeth i
    exact IsNoetherianRing.of_finite (B i) (U i)
  letI (i : ℕ) : IsIntegrallyClosed (U i) := by
    letI : IsDomain ((B i) ⊗[A] C) := Function.Injective.isDomain (embeddedTensorStageMap e (B i) (hA i)) (hInj i)
    letI : IsIntegrallyClosed ((B i) ⊗[A] C) := hNormal i
    exact isIntegrallyClosed_of_equiv (A := (B i) ⊗[A] C) (eStage i).toRingEquiv
  have hGeneric (i : ℕ) : @Algebra.IsUnramifiedAt (B i) (U i) _ _ _ ⊥ Ideal.bot_prime :=
    isUnramifiedAt_bot_of_isIntegral_of_charZero (hScalars i)
  have hContract {i j : ℕ} (hij : i ≤ j) {Q : PrimeSpectrum (U j)}
      (hQ : Q ∈ heightOneRamificationPrimes (B j) (U j)) :
      PrimeSpectrum.comap (Subring.inclusion (hU hij)) Q ∈ heightOneRamificationPrimes (B i) (U i) := by
    letI : Algebra (B i) (B j) := (Subring.inclusion (hB hij)).toAlgebra
    letI : Module.Flat (B i) (B j) := hTransitionFlat hij
    letI : Algebra (B i) (U j) := ((algebraMap (B j) (U j)).comp (algebraMap (B i) (B j))).toAlgebra
    letI : IsScalarTower (B i) (B j) (U j) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let t := embeddedTensorStageTransitionEquiv e (B i) (hA i) (hInj i) (B j) (hA j) (hB hij) (hInj j)
    have ht : ((t.toAlgHom.restrictScalars (B i)).comp
        Algebra.TensorProduct.includeRight).toRingHom = Subring.inclusion (hU hij) := by
      apply RingHom.ext
      intro d
      apply Subtype.ext
      exact embeddedTensorStageTransitionEquiv_one e (B i) (hA i) (hInj i)
        (B j) (hA j) (hB hij) (hInj j) d
    rw [← ht]
    exact comap_mem_heightOneRamificationPrimes_of_flat_tensor t (hGeneric i) hQ
  let eLimit (i : ℕ) := embeddedTensorStageLimitEquiv e (B i) (hA i) (hInj i)
  refine ⟨fun _ Q _ => isUnramifiedAt_of_etale Q.asIdeal, fun hUnram => ?_⟩
  obtain ⟨i, hi⟩ := exists_stage_without_heightOne_ramification_of_upper_limit B U hU
    (embeddedTensorStage_cover e B hA hB hCover) hContract hGeneric (eLimit 0)
    (embeddedTensorStageLimitEquiv_one e (B 0) (hA 0) (hInj 0)) hUnram
  letI : Algebra.Etale (B i) (U i) := hPurity i (U i) (hScalars i) hi
  exact Algebra.Etale.of_equiv (eLimit i)

end

end EValuesFactorization
