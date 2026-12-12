import EValuesFactorization.BorelCompanionCommonClearingIndicial
import ScalarGaugeExponentArithmetic
import PowerSeriesEulerPochhammer
import RegularScalarGaugeFieldTransport
import SourceEulerMatrixFieldMap
import SelectedScalarFieldMapTransport

/-! Rational Frobenius exponents of the Borel companion. -/

noncomputable section

open NumberField Polynomial StrictEUnit
open scoped BigOperators Matrix Polynomial Classical

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- The recurrence in the same regular companion forces every nonzero
eigenvector to be a multiple of the falling-powers vector. -/
theorem regularResidueIndicial_of_eigenvector (n : ℕ) (τ : K) (β : Fin (n + 1) → K)
    (a : K) (v : Fin (n + 1) → K) (hv : v ≠ 0)
    (h : regularCompanionResidue n τ β *ᵥ v = a • v) :
    (regularResidueIndicial n τ β).eval a = 0 := by
  classical
  have hc := constantCompanion_column_action n (1 : K) (fun j => β j / τ) v
  have hstep (i : Fin n) : v i.succ = (a - (i.val : K)) * v i.castSucc := by
    have he := congrFun h i.castSucc
    rw [regularCompanionResidue, Matrix.add_mulVec, Pi.add_apply, hc.2, one_mul,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at he
    change v i.succ + (i.val : K) * v i.castSucc = a * v i.castSucc at he
    rw [sub_mul, ← he, add_sub_cancel_right]
  have hvPow (i : Fin (n + 1)) : v i = v 0 * (descPochhammer K i.val).eval a := by
    induction i using Fin.induction with
    | zero => simp [descPochhammer_zero]
    | succ i ih =>
      rw [hstep, ih, Fin.val_succ, Fin.coe_castSucc, descPochhammer_succ_eval]
      ring
  have hv0 : v 0 ≠ 0 := by
    intro he
    apply hv
    funext j
    rw [hvPow j, he, zero_mul, Pi.zero_apply]
  have hLast := congrFun h (Fin.last n)
  rw [regularCompanionResidue, Matrix.add_mulVec, Pi.add_apply, hc.1,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hLast
  change (∑ j, β j / τ * v j) + (n : K) * v (Fin.last n) = a * v (Fin.last n) at hLast
  have he : (∑ j, β j / τ * v j) = (a - (n : K)) * v (Fin.last n) := by
    rw [sub_mul, ← hLast, add_sub_cancel_right]
  have hsum : (∑ j : Fin (n + 1), β j / τ * v j) =
      v 0 * ∑ j : Fin (n + 1), β j / τ * (descPochhammer K j.val).eval a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hvPow j, mul_left_comm]
  rw [hsum, hvPow (Fin.last n), Fin.val_last, mul_left_comm] at he
  have hCancel := mul_left_cancel₀ hv0 he
  simp only [regularResidueIndicial, eval_sub, eval_finset_sum, eval_mul, eval_C,
    descPochhammer_succ_eval, hCancel]
  ring

private theorem sameCompanionEuler_cyclicShape (n : ℕ) (T : K[X])
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) :
    EulerCyclicShape (sameCompanionEulerPowerSeriesMatrix n T U) := by
  constructor
  · intro i j hij
    cases i using Fin.lastCases with
    | last => simp only [Fin.val_last] at hij; omega
    | cast i =>
      change i.val + 1 < j.val at hij
      have h₁ : i.succ ≠ j := by
        intro h
        have he : i.val + 1 = j.val := congrArg Fin.val h
        omega
      have h₂ : i.castSucc ≠ j := by
        intro h
        have he : i.val = j.val := congrArg Fin.val h
        omega
      simp [sameCompanionEulerPowerSeriesMatrix, h₁, h₁.symm, h₂]
  · intro i j hij
    cases i using Fin.lastCases with
    | last => simp only [Fin.val_last] at hij; omega
    | cast i =>
      have ht : j = i.succ := Fin.ext hij
      subst j
      have hh : i.castSucc ≠ i.succ := by
        intro h
        have he : i.val = i.val + 1 := congrArg Fin.val h
        omega
      simp [sameCompanionEulerPowerSeriesMatrix, hh]

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem borelCompanion_scalarGauge_roots_rational {L : Type*} [Field L]
    [NumberField K] [NumberField L] (φ : K →+* L)
    (n : ℕ) (c : Fin (n + 1) → RatFunc K) (T : K[X])
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j)
    (hRegular : ∀ j, U (Fin.last n) j ≠ 0 →
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1))
    (hArithmetic : WideE.HasSubfactorialConnectionDenominators T U)
    (b : Fin (n + 2) → PowerSeries K) (hb : b (Fin.last (n + 1)) = 1)
    (G H : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries K)) (hGH : G * H = 1) (hHG : H * G = 1)
    (hGauge : Matrix.of (fun i j => powerSeriesEuler (G i j)) + G * sameCompanionEulerPowerSeriesMatrix n T U =
      scalarEulerPowerSeriesCompanion (n + 1) b * G) (a : L)
    (ha : ((scalarEulerCoefficientSymbol (n + 1) (fun i k => PowerSeries.coeff K k (b i)) 0).map φ).eval a = 0) :
    ∃ q : ℚ, (q : L) = a := by
  let e := borelAtFinitePoint φ (0 : L)
  have he (p : K[X]) : e p = p.map φ := by
    change (p.map φ).comp (X + Polynomial.C 0) = _
    simp
  let T' := T.map φ
  let U' := U.map (fun p => p.map φ)
  have hU' : U.map e = U' := Matrix.ext fun i j => he (U i j)
  obtain ⟨c', hT', hClear', hArithmetic'⟩ := borelCompanion_atFinitePoint_clearing φ 0 n c T U hT hClear hArithmetic
  change e T ≠ 0 at hT'
  change (∀ i j, algebraMap L[X] (RatFunc L) ((U.map e) i j) = algebraMap L[X] (RatFunc L) (e T) *
    minimalDerivativeCompanion (n + 1) c' i j) at hClear'
  change WideE.HasSubfactorialConnectionDenominators (e T) (U.map e) at hArithmetic'
  have hTe : e T = T' := he T
  rw [hTe] at hT' hClear' hArithmetic'
  rw [hU'] at hClear' hArithmetic'
  have hLower (j : Fin (n + 1)) (hj : U' (Fin.last n) j ≠ 0) :
      T'.natTrailingDegree + j.val ≤ (U' (Fin.last n) j).natTrailingDegree + (n + 1) := by
    change (U (Fin.last n) j).map φ ≠ 0 at hj
    change (T.map φ).natTrailingDegree + j.val ≤ ((U (Fin.last n) j).map φ).natTrailingDegree + (n + 1)
    rw [polynomial_natTrailingDegree_map, polynomial_natTrailingDegree_map]
    exact hRegular j ((Polynomial.map_ne_zero_iff φ.injective).mp hj)
  let f := PowerSeries.map φ
  let D := sameCompanionEulerPowerSeriesMatrix n T' U'
  let b' := fun i => f (b i)
  let G' := G.map f
  let H' := H.map f
  have hD : (sameCompanionEulerPowerSeriesMatrix n T U).map f = D :=
    sameCompanionEulerPowerSeriesMatrix_field_map φ n T U hT
  obtain ⟨hGH', hHG', hG'⟩ := monicScalarGauge_field_map φ _ G H b hb hGH hHG hGauge
  rw [hD] at hG'
  have ha' : (scalarEulerCoefficientSymbol (n + 1) (fun i k => PowerSeries.coeff L k (b' i)) 0).eval a = 0 := by
    rw [← scalarEulerCoefficientSymbol_field_map φ b 0]
    exact ha
  have hb' : b' (Fin.last (n + 1)) = 1 := by rw [show b' (Fin.last (n + 1)) = f (b (Fin.last (n + 1))) from rfl, hb, map_one]
  let C₀ := D.map (PowerSeries.constantCoeff L)
  let B₀ := (scalarEulerPowerSeriesCompanion (n + 1) b').map (PowerSeries.constantCoeff L)
  let G₀ := G'.map (PowerSeries.constantCoeff L)
  let H₀ := H'.map (PowerSeries.constantCoeff L)
  have hG₀H₀ : G₀ * H₀ = 1 := by
    change (PowerSeries.constantCoeff L).mapMatrix G' * (PowerSeries.constantCoeff L).mapMatrix H' = 1
    rw [← map_mul, show G' * H' = 1 from hGH', map_one]
  have hH₀G₀ : H₀ * G₀ = 1 := by
    change (PowerSeries.constantCoeff L).mapMatrix H' * (PowerSeries.constantCoeff L).mapMatrix G' = 1
    rw [← map_mul, show H' * G' = 1 from hHG', map_one]
  have hG₀ : G₀ * C₀ = B₀ * G₀ := regularScalarGauge_residue_intertwining D _ G' hG'
  have hC₀H₀ : C₀ * H₀ = H₀ * B₀ := by
    calc
      _ = H₀ * (G₀ * C₀) * H₀ := by rw [← mul_assoc, hH₀G₀, one_mul]
      _ = _ := by rw [hG₀, mul_assoc, mul_assoc, hG₀H₀, mul_one]
  let w : Fin (n + 1) → L := fun i => a ^ i.val
  let v := H₀ *ᵥ w
  have hw : B₀ *ᵥ w = a • w := monicScalarIndicial_root_eigenvector b' hb' a ha'
  have hv : C₀ *ᵥ v = a • v := by
    change C₀ *ᵥ (H₀ *ᵥ w) = _
    rw [Matrix.mulVec_mulVec, hC₀H₀, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  have hv₀ : v ≠ 0 := by
    intro hv₀
    have h : G₀ *ᵥ v = w := by
      change G₀ *ᵥ (H₀ *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hG₀H₀, Matrix.one_mulVec]
    rw [hv₀, Matrix.mulVec_zero] at h
    have h₀ : (0 : L) = 1 := by simpa [w] using congrFun h 0
    exact zero_ne_one h₀
  have hRes : C₀ = regularCompanionResidue n (T'.coeff T'.natTrailingDegree)
      (polynomialCompanionFace n 1 1 T' U') := sameCompanionEulerPowerSeriesMatrix_constantCoeff n T' U'
  rw [hRes] at hv
  exact borelRegularResidueIndicial_rational_roots n c' T' U' hT' hClear' hLower hArithmetic' a
    (regularResidueIndicial_of_eigenvector _ _ _ a v hv₀ hv)

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The actual regular Euler companion of a Borel connection has a full
logarithmic frame over its original number field with rational exponents. -/
theorem exists_actualBorelEulerLogFrame [NumberField K]
    (n : ℕ) (c : Fin (n + 1) → RatFunc K) (T : K[X])
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X]) (hT : T ≠ 0)
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) = algebraMap K[X] (RatFunc K) T *
      minimalDerivativeCompanion (n + 1) c i j)
    (hArithmetic : WideE.HasSubfactorialConnectionDenominators T U) :
    let C := sameCompanionEulerPowerSeriesMatrix n T U
    ∃ (a : Fin (n + 1) → ℚ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial (LaurentSeries K))),
      Y.det ≠ 0 ∧ ∀ i j, twistedLogPolynomialEuler (a j : K) (Y i j) =
        (C.map logPowerSeriesEmbedding * Y) i j := by
  intro C
  have hReg := hArithmetic.reciprocalRegularSingularBounds n c T U hT hClear
  let p := sameCompanionScalarTuple (n + 1) (Nat.succ_pos n) T U
  have hLower (j : Fin (n + 1)) (hj : U (Fin.last n) j ≠ 0) :
      T.natTrailingDegree + j.val ≤ (U (Fin.last n) j).natTrailingDegree + (n + 1) := by
    have hLast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    have hP : p j.castSucc ≠ 0 := by
      simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, hLast, neg_ne_zero] using hj
    simpa only [p, sameCompanionScalarTuple, Fin.lastCases_castSucc, Fin.lastCases_last, hLast,
      natTrailingDegree_neg, Fin.coe_castSucc] using hReg j.castSucc hP
  obtain ⟨b, G, H, hb, _, hGunit, hHunit, hGauge⟩ := cyclicShape_exists_scalarGauge C (Nat.succ_pos n)
    (sameCompanionEuler_cyclicShape n T U)
  let J := scalarEulerCoefficientSymbol (n + 1) (fun i k => PowerSeries.coeff K k (b i)) 0
  let L := J.SplittingField
  letI : NumberField L := NumberField.of_module_finite K L
  have hb₀ : PowerSeries.constantCoeff K (b (Fin.last (n + 1))) ≠ 0 := by rw [hb, map_one]; exact one_ne_zero
  have hJ₀ : J ≠ 0 := (scalarEulerIndicial_full_order (n + 1) b hb₀).2
  let φ := algebraMap K L
  have hSplit : J.Splits (RingHom.id K) := by
    apply Polynomial.splits_id_of_splits φ (Polynomial.SplittingField.splits J)
    intro x hx
    have hx' : (J.map φ).eval x = 0 :=
      (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff φ.injective).mpr hJ₀)).mp hx
    obtain ⟨q, hq⟩ := borelCompanion_scalarGauge_roots_rational φ n c T U hT hClear hLower
      hArithmetic b hb G H hGunit hHunit hGauge x hx'
    exact ⟨(q : K), (map_ratCast φ q).trans hq⟩
  let e := scalarEulerFrobeniusIndexEquiv (n + 1) b hb₀ hSplit
  let ρ (i : Fin (n + 1)) := frobeniusRootSeedExponent J (e.symm i)
  let Z := frobeniusActualJetMatrix (scalarEulerCoefficientSymbol (n + 1) (fun i k => PowerSeries.coeff K k (b i))) e
  obtain ⟨hDet, hZ, _⟩ := scalarEuler_constructed_frobenius_frame (n + 1) b hb₀ hSplit
  have hρ (i : Fin (n + 1)) : ∃ q : ℚ, (q : K) = ρ i := by
    apply borelCompanion_scalarGauge_roots_rational (RingHom.id K) n c T U hT hClear hLower
      hArithmetic b hb G H hGunit hHunit hGauge
    rw [Polynomial.map_id]
    exact frobeniusRootSeedExponent_isRoot J (e.symm i)
  choose a ha using hρ
  have hA : (fun i => (a i : K)) = ρ := funext ha
  have h := regularEuler_log_frame_pullback C _ G H hGunit hHunit hGauge ρ Z hZ hDet
  refine ⟨a, H.map logPowerSeriesEmbedding * Z, h.1, ?_⟩
  intro i j
  have he := h.2 j i
  rw [← congrFun hA j] at he
  simpa only [Matrix.mul_apply, Matrix.map_apply] using he

end EValuesFactorization
