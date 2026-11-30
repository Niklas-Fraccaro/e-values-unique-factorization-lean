import EValuesFactorization.ExponentialLaurentStage
import EValuesFactorization.PolynomialLaurentStage
import EValuesFactorization.RationalExponentBasis
import EValuesFactorization.ValueTensorStages

/-! The numerical value of the logarithmic integral is transcendental over
the full exponential coefficient algebra. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit LaurentPolynomial
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "L₀" => LaurentSeries k₀

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

private theorem wideLaurentTaylor_mem_formalExponentialField {ι : Type*}
    (phase : ι → k₀) (H : AddSubgroup k₀)
    (hH : ∀ a ∈ H, a ∈ Submodule.span ℤ (Set.range phase))
    (f : WidePunctured) (hf : f ∈ wideExponentialLaurentStage H) :
    wideLaurentTaylor f ∈ IntermediateField.adjoin (formalExponentialCoefficientField phase)
      ({formalLogCoordinate} : Set L₀) := by
  let K₀ := formalExponentialCoefficientField phase
  let K := IntermediateField.adjoin K₀ ({formalLogCoordinate} : Set L₀)
  let e : R₀ →+* L₀ := wideLaurentTaylor.toRingHom.comp puncturedLaurentEmbedding.toRingHom
  have hK₀ {a : L₀} (ha : a ∈ K₀) : a ∈ K := K.algebraMap_mem (⟨a, ha⟩ : K₀)
  have h1 : e (T 1) ∈ K := by
    have he : e (T 1) = formalLogCoordinate :=
      wideLaurentTaylor_coordinate.trans formalLogCoordinate_eq_single.symm
    rw [he]
    exact IntermediateField.mem_adjoin_simple_self _ _
  have hnat (n : ℕ) : e (T (n : ℤ)) ∈ K := by
    rw [← (show (T 1 : R₀) ^ n = T (n : ℤ) by simp [T_pow]), map_pow]
    exact K.pow_mem h1 n
  have hT (j : ℤ) : e (T j) ∈ K := by
    match j with
    | .ofNat n => exact hnat n
    | .negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]
      let m : ℤ := ((n + 1 : ℕ) : ℤ)
      have he : e (T (-m)) * e (T m) = 1 := by
        rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
      rw [eq_inv_of_mul_eq_one_left he]
      exact K.inv_mem (hnat (n + 1))
  have hR (r : R₀) : e r ∈ K := by
    induction r using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact K.add_mem hp hq
    | C_mul_T j c =>
      rw [map_mul]
      apply K.mul_mem _ (hT j)
      apply hK₀
      change wideLaurentTaylor (puncturedLaurentEmbedding (C c)) ∈ K₀
      rw [wideLaurentTaylor_C, ← LaurentSeries.algebraMap_apply]
      exact K₀.algebraMap_mem c
  unfold wideExponentialLaurentStage at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [wideLaurentTaylor_exponential]
    exact hK₀ (formalLaurentExponential_mem_coefficientField_of_mem_intSpan phase (hH a a.property))
  | algebraMap r => exact hR r
  | add x y _ _ hx hy => rw [map_add]; exact K.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact K.mul_mem hx hy

private theorem transcendental_wideLogIntegral (H : AddSubgroup k₀)
    (hH : H.FG) (hOne : (1 : k₀) ∈ H) :
    Transcendental (wideExponentialLaurentStage H) (restrictWide logIntegral_isWideEFunction) := by
  obtain ⟨n, phase, hphase, hspan⟩ := exists_rationallyIndependent_exponentBasis H hH
  let K := IntermediateField.adjoin (formalExponentialCoefficientField phase)
    ({formalLogCoordinate} : Set L₀)
  let A := wideExponentialLaurentStage H
  let f := restrictWide logIntegral_isWideEFunction
  let ρ : WidePunctured →+* L₀ := wideLaurentTaylor.toRingHom
  let e : A →+* L₀ := ρ.comp A.toSubring.subtype
  let j : A →+* K := e.codRestrict K.toSubring fun x =>
    wideLaurentTaylor_mem_formalExponentialField phase H (fun a ha => (hspan a).mp ha) x x.property
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (wideLaurentTaylor_injective (congrArg ((↑) : K → L₀) h))
  apply transcendental_widePunctured_of_realization A f j hj ρ (fun _ => rfl)
  change Transcendental K (ρ f)
  rw [show ρ f = formalLogIntegral from wideLaurentTaylor_logIntegral]
  exact formalLogIntegral_transcendental_of_one_mem_intSpan phase hphase ((hspan 1).mp hOne)

private theorem wideLogIntegral_derivation_mem (H : AddSubgroup k₀) (hOne : (1 : k₀) ∈ H) :
    widePuncturedDerivation (restrictWide logIntegral_isWideEFunction) ∈ wideExponentialLaurentStage H := by
  let A := wideExponentialLaurentStage H
  let f := restrictWide logIntegral_isWideEFunction
  have he := wideEulerDerivation_logIntegral
  rw [wideEulerDerivation_apply, ← puncturedLaurentEmbedding_coordinate] at he
  have hInv : puncturedLaurentEmbedding (T (-1)) * puncturedLaurentEmbedding (T 1) = 1 := by
    rw [← map_mul, ← T_add, show (-1 : ℤ) + 1 = 0 by decide, T_zero, map_one]
  change widePuncturedDerivation f ∈ A
  have h : widePuncturedDerivation f =
      puncturedLaurentEmbedding (T (-1)) * (wideLaurentExponential 1 - 1) := by
    rw [← he, ← mul_assoc, hInv, one_mul]
  rw [h]
  exact A.mul_mem (A.algebraMap_mem (T (-1))) (A.sub_mem (wideLaurentExponential_mem_stage hOne) A.one_mem)

private def logIntegralSubgroupScalarAlgebra (H : AddSubgroup k₀) :
    Algebra (exponentialSubgroupAlgebra H) ℂ :=
  (exponentialSubgroupAlgebra H).toSubring.subtype.toAlgebra

/-- The value in Lemma 16 is transcendental over each finite exponential
coefficient algebra containing the distinguished exponential. -/
theorem transcendental_logIntegral_value_over_lattice (H : AddSubgroup k₀)
    (hH : H.FG) (hOne : (1 : k₀) ∈ H) :
    letI := logIntegralSubgroupScalarAlgebra H
    Transcendental (exponentialSubgroupAlgebra H) (logIntegral 1) := by
  letI := logIntegralSubgroupScalarAlgebra H
  let A := wideExponentialLaurentStage H
  let f := restrictWide logIntegral_isWideEFunction
  have ht := transcendental_wideLogIntegral H hH hOne
  have hA := wideExponentialLaurentStage_stable H
  have hf := widePolynomialLaurentStage_le A f (wideLogIntegral_derivation_mem H hOne)
  let φ := widePolynomialLaurentStageFiberEvaluation A f ht hA hf
  let e := wideExponentialLaurentStageFiberEquiv H
  letI := polynomialHomCoefficientAlgebra φ
  have htFiber := transcendental_widePolynomialLaurentStage_value A f ht hA hf
  change Transcendental (A ⧸ wideStageFiberIdeal A) (logIntegral 1) at htFiber
  apply htFiber.of_ringHom_of_comp_eq e.symm.toRingHom (RingHom.id ℂ) e.symm.injective
  apply RingHom.ext
  intro c
  change φ (Polynomial.C (e.symm c)) = (c : ℂ)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm c)
  rw [← ha, widePolynomialLaurentStageFiberEvaluation_C]
  have he : (e (Ideal.Quotient.mk _ a) : ℂ) = c := by rw [ha, e.apply_symm_apply]
  exact (wideExponentialLaurentStageFiberEquiv_mk_coe H a).symm.trans he

private def logIntegralScalarAlgebra : Algebra exponentialAlgebra ℂ :=
  exponentialAlgebra.toSubring.subtype.toAlgebra

/-- The value at one of the strict logarithmic integral is transcendental
over the full exponential coefficient algebra. -/
theorem transcendental_logIntegral_value :
    letI := logIntegralScalarAlgebra
    Transcendental exponentialAlgebra (logIntegral 1) := by
  classical
  letI := logIntegralScalarAlgebra
  intro ha
  obtain ⟨p, hp, hroot⟩ := ha
  obtain ⟨Λ, hΛ, hfg, hcover, hzero⟩ := exists_exhaustion_exponentLattices
  have hc := coefficientLatticeStage_cover Λ hΛ hcover
  have hfinite (s : Finset ℕ) : ∃ n, ∀ i ∈ s, p.coeff i ∈ coefficientLatticeStage (Λ n) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert j s _ ih =>
      obtain ⟨m, hm⟩ := hc (p.coeff j)
      obtain ⟨n, hn⟩ := ih
      refine ⟨max m n, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact coefficientLatticeStage_mono (hΛ (le_max_left _ _)) hm
      · exact coefficientLatticeStage_mono (hΛ (le_max_right _ _)) (hn i hi)
  obtain ⟨n, hn⟩ := hfinite p.support
  have hOne : (1 : k₀) ∈ Λ n := hΛ (Nat.zero_le n) (by rw [hzero]; exact AddSubgroup.subset_closure rfl)
  let j := (exponentialSubgroupToAlgebra (Λ n)).toRingHom
  have hcoeff (i : ℕ) : p.coeff i ∈ j.range := by
    by_cases hi : i ∈ p.support
    · exact hn i hi
    · rw [Polynomial.not_mem_support_iff.mp hi]
      exact j.range.zero_mem
  obtain ⟨q, hq⟩ := Polynomial.mem_map_range j |>.mpr hcoeff
  change q.map j = p at hq
  have hqne : q ≠ 0 := fun h => hp (by rw [← hq, h, Polynomial.map_zero])
  letI := logIntegralSubgroupScalarAlgebra (Λ n)
  apply (transcendental_logIntegral_value_over_lattice (Λ n) (hfg n) hOne)
  refine ⟨q, hqne, ?_⟩
  change Polynomial.eval₂ ((algebraMap exponentialAlgebra ℂ).comp j) (logIntegral 1) q = 0
  rw [← Polynomial.eval₂_map, hq]
  exact hroot

/-- The numerical embedding of the fraction field of exponential coefficients. -/
def exponentialFractionEvaluation : FractionRing exponentialAlgebra →+* ℂ := by
  letI := logIntegralScalarAlgebra
  exact IsFractionRing.lift (g := algebraMap exponentialAlgebra ℂ) (fun _ _ h => Subtype.ext h)

/-- Lemma 16 over the fraction field of the full exponential coefficient algebra. -/
theorem transcendental_logIntegral_value_over_fractionRing :
    letI := exponentialFractionEvaluation.toAlgebra
    Transcendental (FractionRing exponentialAlgebra) (logIntegral 1) := by
  letI := logIntegralScalarAlgebra
  letI := exponentialFractionEvaluation.toAlgebra
  letI : IsScalarTower exponentialAlgebra (FractionRing exponentialAlgebra) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap
      (K := FractionRing exponentialAlgebra) (g := algebraMap exponentialAlgebra ℂ)
      (fun _ _ h => Subtype.ext h) a).symm
  intro h
  exact transcendental_logIntegral_value
    ((IsFractionRing.isAlgebraic_iff exponentialAlgebra (FractionRing exponentialAlgebra) ℂ).mpr h)

theorem logIntegral_value_not_mem_exponentialAlgebra : logIntegral 1 ∉ exponentialAlgebra := by
  intro h
  letI := logIntegralScalarAlgebra
  exact transcendental_logIntegral_value
    (isAlgebraic_algebraMap (R := exponentialAlgebra) (A := ℂ) ⟨logIntegral 1, h⟩)

theorem logIntegral_value_mem_strictValues : logIntegral 1 ∈ strictEValueSubring :=
  (strictEValue_iff_at_one _).mpr ⟨logIntegral, logIntegral_isStrictEFunction, rfl⟩

theorem logIntegral_value_mem_wideValues : logIntegral 1 ∈ WideE.valueSubring :=
  (wideLaurentEvaluation (restrictWide logIntegral_isWideEFunction)).property

theorem exponentialAlgebra_lt_strict : exponentialAlgebra.toSubring < strictEValueSubring :=
  lt_of_le_not_le exponentialAlgebra_le_strict fun h =>
    logIntegral_value_not_mem_exponentialAlgebra (h logIntegral_value_mem_strictValues)

theorem exponentialAlgebra_lt_wide : exponentialAlgebra.toSubring < WideE.valueSubring :=
  lt_of_le_not_le exponentialAlgebra_le_wide fun h =>
    logIntegral_value_not_mem_exponentialAlgebra (h logIntegral_value_mem_wideValues)

end

end EValuesFactorization
