import EValuesFactorization.NumberFieldTameCoverOfDeckFrames

/-! One finite coefficient field for the prescribed lower and upper frames. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

local notation "I" d:max => Fin (d + 1)
local notation "B" K:max => (LaurentSeries K)[X]

private def FourierCoverDeckFrame.coefficientsIn {d : ℕ} (f : FourierCoverDeckFrame k d)
    (F : IntermediateField ℚ k) : Prop :=
  (∀ i j n, f.connection i j n ∈ F) ∧ (∀ j, f.phase j ∈ F) ∧
  (f.originRoot : k) ∈ F ∧ (f.infinityRoot : k) ∈ F ∧
  (∀ i j t n, ((f.origin.val i j).coeff t).coeff n ∈ F) ∧
  (∀ i j t n, ((f.infinity.val i j).coeff t).coeff n ∈ F)

omit [Algebra.IsAlgebraic ℚ k] in
private theorem FourierCoverDeckFrame.coefficientsIn_mono {d : ℕ} {f : FourierCoverDeckFrame k d}
    {F G : IntermediateField ℚ k} (h : F ≤ G) (hf : f.coefficientsIn F) : f.coefficientsIn G := by
  obtain ⟨hA, hp, hz, hzi, h₀, hi⟩ := hf
  exact ⟨fun i j n => h (hA i j n), fun j => h (hp j), h hz, h hzi,
    fun i j t n => h (h₀ i j t n), fun i j t n => h (hi i j t n)⟩

set_option maxHeartbeats 850000 in
private theorem FourierCoverDeckFrame.exists_coefficientsIn {d : ℕ} (f : FourierCoverDeckFrame k d) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧ f.coefficientsIn F := by
  obtain ⟨F₀, hF₀, hCoeff₀⟩ := exists_finiteCoefficientField_of_coverOriginFrame
    f.originDegree_pos f.connection f.origin.val f.originEquation
  obtain ⟨Finf, hFinf, hCoeffInf⟩ := exists_finiteCoefficientField_of_coverInfinityFrame
    f.infinityDegree_pos f.connection f.phase f.infinity.val f.infinityEquation
  letI : FiniteDimensional ℚ F₀ := hF₀
  letI : FiniteDimensional ℚ Finf := hFinf
  obtain ⟨F, hF, hFA, hPhase, hz, hzi, h₀, hi⟩ := exists_commonFiniteCoverCoefficientField
    F₀ Finf f.connection f.origin.val f.infinity.val f.phase f.originRoot f.infinityRoot hCoeff₀ hCoeffInf
  exact ⟨F, hF, hFA, hPhase, hz, hzi, h₀, hi⟩

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 1150000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem FourierCoverDeckFrame.exists_rankedPrefactorAndDual_over_coefficients {d : ℕ}
    (f : FourierCoverDeckFrame k d) (F : IntermediateField ℚ k) (h : f.coefficientsIn F) :
    ∃ primal dual : RankedFourierLaurentLogFrame F (Fin f.originDegree) d,
      f.prefactor.val = primal.prefactor.val.map (laurentSeriesMap F.toSubfield.subtype) ∧
      dual.prefactor.val = (primal.prefactor⁻¹).valᵀ := by
  obtain ⟨hFA, hPhase, hz, hzi, h₀, hi⟩ := h
  obtain ⟨A', phase', ζ', ζi', Z₀, Zinf, _, _, _, _, hζ', hζi', hZ₀, _,
      hZOrigin, hZDeck, hZInfinity, hZDeckInfinity⟩ :=
    exists_coverDeckFrames_over_coefficientField f.originDegree_pos f.infinityDegree_pos
      f.originRoot f.infinityRoot f.originPrimitive f.infinityPrimitive f.originWeight f.infinityWeight
      f.connection f.phase f.origin f.infinity f.originEquation f.originDeck f.infinityEquation f.infinityDeck
      F hFA hPhase hz hzi h₀ hi
  obtain ⟨primal, _, _, _, _, hLiteral, _, _, hDualRank⟩ :=
    exists_rankedFourierLaurentLogFrame_of_coverDeckFrames f.originDegree_pos f.infinityDegree_pos
      ζ' ζi' hζ' hζi' f.originWeight f.infinityWeight A' phase' Z₀ Zinf
      hZOrigin hZDeck hZInfinity hZDeckInfinity
  obtain ⟨dual, _, _, _, hDual⟩ := exists_rankedFourierLaurentLogFrame_inverseTranspose primal hDualRank
  let e := F.toSubfield.subtype
  have hCoeff (i j : I d) (t : ℕ) (n : ℤ) :
      e (((primal.logFrame i j).coeff t).coeff n) =
        ((f.origin.val i j).coeff t).coeff ((f.originDegree : ℤ) * n + (f.originWeight j).val) := by
    rw [hLiteral]
    have h := congrArg (fun M : Matrix (I d) (I d) (B k) =>
      ((M i j).coeff t).coeff ((f.originDegree : ℤ) * n + (f.originWeight j).val)) hZ₀
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, stage38_logMap_coeff] using h
  have hPrefactor : primal.logFrame.map (fun f => f.coeff 0) = primal.prefactor.val := by
    have h := sourceLogFrame_coeff_of_finiteLogMatrixExponential
      primal.prefactor.val primal.logGenerator primal.nilpotentGenerator 0
    rw [← primal.logFactorization] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, map_one, mul_one] using h
  have hPrefactorCoeff (i j : I d) (n : ℤ) :
      e ((primal.prefactor.val i j).coeff n) =
        ((f.origin.val i j).coeff 0).coeff ((f.originDegree : ℤ) * n + (f.originWeight j).val) := by
    rw [← hPrefactor]
    exact hCoeff i j 0 n
  exact ⟨primal, dual, (map_laurentPrefactor_eq_of_deckFactorization e f.originDegree_pos f.originWeight
    f.origin.val primal.prefactor.val f.prefactor.val f.logGenerator f.nilpotentGenerator
    hPrefactorCoeff f.originFactorization).symm, hDual⟩

/-- Both specified prefactors and the upper dual are realized by ranked
Fourier sources over one finite subfield of the original ground. -/
theorem exists_numberFieldCommonRankedDeckFrames {d₀ d₁ : ℕ}
    (lower : FourierCoverDeckFrame k d₀) (upper : FourierCoverDeckFrame k d₁) :
    ∃ (F : IntermediateField ℚ k)
      (lower' : RankedFourierLaurentLogFrame F (Fin lower.originDegree) d₀)
      (upper' dual : RankedFourierLaurentLogFrame F (Fin upper.originDegree) d₁),
      FiniteDimensional ℚ F ∧
      lower.prefactor.val = lower'.prefactor.val.map (laurentSeriesMap F.toSubfield.subtype) ∧
      upper.prefactor.val = upper'.prefactor.val.map (laurentSeriesMap F.toSubfield.subtype) ∧
      dual.prefactor.val = (upper'.prefactor⁻¹).valᵀ := by
  obtain ⟨F₀, hF₀, h₀⟩ := lower.exists_coefficientsIn
  obtain ⟨F₁, hF₁, h₁⟩ := upper.exists_coefficientsIn
  letI : FiniteDimensional ℚ F₀ := hF₀
  letI : FiniteDimensional ℚ F₁ := hF₁
  let F := F₀ ⊔ F₁
  obtain ⟨lower', _, hLower, _⟩ := lower.exists_rankedPrefactorAndDual_over_coefficients
    F (FourierCoverDeckFrame.coefficientsIn_mono le_sup_left h₀)
  obtain ⟨upper', dual, hUpper, hDual⟩ := upper.exists_rankedPrefactorAndDual_over_coefficients
    F (FourierCoverDeckFrame.coefficientsIn_mono le_sup_right h₁)
  exact ⟨F, lower', upper', dual, inferInstance, hLower, hUpper, hDual⟩

end EValuesFactorization
