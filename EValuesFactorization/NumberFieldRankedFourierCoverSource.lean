import EValuesFactorization.NumberFieldCoverFrameEquation
import EValuesFactorization.RankedFourierCoverSource
import EValuesFactorization.FormalDeckFrameCoefficientField

/-! The local cover frames give a ranked source over one finite number field. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
  [Fintype ι] [DecidableEq ι]

local notation "B" f:max => (LaurentSeries f)[X]

set_option synthInstance.maxHeartbeats 85000

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 2200000 in
/-- The literal origin and infinity frames descend to any specified field
containing the coefficients of both equations and both deck actions. -/
theorem exists_coverDeckFrames_over_coefficientField
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (w : ι → Fin q) (wi : ι → Fin qi)
    (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k)
    (Y₀ Yinf : (Matrix ι ι (B k))ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζ : k) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζi : k) ^ (wi j).val)))
    (F : IntermediateField ℚ k)
    (hFA : ∀ i j n, A i j n ∈ F) (hPhase : ∀ j, phase j ∈ F)
    (hz : (ζ : k) ∈ F) (hzi : (ζi : k) ∈ F)
    (h₀ : ∀ i j d n, ((Y₀.val i j).coeff d).coeff n ∈ F)
    (hi : ∀ i j d n, ((Yinf.val i j).coeff d).coeff n ∈ F) :
    ∃ (A' : Matrix ι ι (LaurentPolynomial F)) (phase' : ι → F)
      (ζ' ζi' : Fˣ) (Z₀ Zinf : (Matrix ι ι (B F))ˣ),
      (∀ i j, mapLaurentPolynomialCoefficients F.toSubfield.subtype (A' i j) = A i j) ∧
      (∀ j, F.toSubfield.subtype (phase' j) = phase j) ∧
      Units.map F.toSubfield.subtype.toMonoidHom ζ' = ζ ∧
      Units.map F.toSubfield.subtype.toMonoidHom ζi' = ζi ∧
      IsPrimitiveRoot (ζ' : F) q ∧ IsPrimitiveRoot (ζi' : F) qi ∧
      (stage38_logMap F.toSubfield.subtype).mapMatrix Z₀.val = Y₀.val ∧
      (stage38_logMap F.toSubfield.subtype).mapMatrix Zinf.val = Yinf.val ∧
      (matrixDerivative (formalLaurentLogDerivation q) Z₀.val =
        (((single (1 : ℤ) (1 : F) • (A'.map laurentPolynomialToSeries)ᵀ).map
          (TateDisk.formalLaurentExpand F q hq)).map Polynomial.C) * Z₀.val) ∧
      (Z₀.val.map (formalLogRescale ζ') =
        Z₀.val * Matrix.diagonal (fun j => algebraMap F (B F) ((ζ' : F) ^ (w j).val))) ∧
      (matrixDerivative (formalInfinityLaurentLogDerivation qi) Zinf.val +
        Zinf.val * Matrix.diagonal (fun j => algebraMap F (B F) (phase' j)) =
          ((A'ᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand F qi hqi)).map
            Polynomial.C * Zinf.val) ∧
      Zinf.val.map (formalLogRescale ζi') =
        Zinf.val * Matrix.diagonal (fun j => algebraMap F (B F) ((ζi' : F) ^ (wi j).val)) := by
  let e := F.toSubfield.subtype
  let E := stage38_laurentMap e
  let β := stage38_logMap e
  have hA (i j : ι) : ∃ f : LaurentPolynomial F, mapLaurentPolynomialCoefficients e f = A i j :=
    exists_laurentPolynomial_over_coefficientField F (A i j) (hFA i j)
  choose a' hA' using hA
  let A' : Matrix ι ι (LaurentPolynomial F) := a'
  let phase' (j : ι) : F := ⟨phase j, hPhase j⟩
  let ζ' : Fˣ := Units.mk0 ⟨(ζ : k), hz⟩ (fun h => ζ.ne_zero (congrArg Subtype.val h))
  let ζi' : Fˣ := Units.mk0 ⟨(ζi : k), hzi⟩ (fun h => ζi.ne_zero (congrArg Subtype.val h))
  have hζ' {r : ℕ} (v : Fˣ) (a : kˣ) (h : e (v : F) = (a : k)) (ha : IsPrimitiveRoot (a : k) r) :
      IsPrimitiveRoot (v : F) r := by
    constructor
    · apply e.injective
      rw [map_pow, map_one, h, ha.pow_eq_one]
    · intro n hn
      apply ha.dvd_of_pow_eq_one
      rw [← h, ← map_pow, hn, map_one]
  let C₀ : Matrix ι ι (LaurentSeries F) := single (1 : ℤ) (1 : F) • (A'.map laurentPolynomialToSeries)ᵀ
  let U₀ := single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ
  let Cinf := ((A' : Matrix ι ι (LaurentPolynomial F))ᵀ).map laurentPolynomialToSeriesAtInfinity
  let Uinf := Aᵀ.map laurentPolynomialToSeriesAtInfinity
  have hMap₀ (i j : ι) : E (C₀ i j) = U₀ i j := by
    change E (single (1 : ℤ) (1 : F) * laurentPolynomialToSeries (A' j i)) =
      single (1 : ℤ) (1 : k) * laurentPolynomialToSeries (A j i)
    have hMonomial : E (single (1 : ℤ) (1 : F)) = single (1 : ℤ) (1 : k) := by
      change (single (1 : ℤ) (1 : F)).map e = _
      calc
        _ = single (1 : ℤ) (e 1) := HahnSeries.map_single e.toZeroHom
        _ = _ := congrArg (single (1 : ℤ)) (map_one e)
    have hEntry : E (laurentPolynomialToSeries (A' j i)) = laurentPolynomialToSeries (A j i) :=
      (formalCoverFieldMap_laurentPolynomial e (A' j i)).trans (congrArg laurentPolynomialToSeries (hA' j i))
    exact (map_mul E _ _).trans (congrArg₂ (· * ·) hMonomial hEntry)
  have hMapInf (i j : ι) : E (Cinf i j) = Uinf i j := by
    change E (laurentPolynomialToSeriesAtInfinity (A' j i)) = laurentPolynomialToSeriesAtInfinity (A j i)
    rw [formalCoverFieldMap_laurentPolynomialAtInfinity, hA']
  have hMap {r : ℕ} (hr : 0 < r) (C : Matrix ι ι (LaurentSeries F)) (U : Matrix ι ι (LaurentSeries k))
      (hCU : ∀ i j, E (C i j) = U i j) :
      β.mapMatrix ((C.map (TateDisk.formalLaurentExpand F r hr)).map Polynomial.C) =
        (U.map (TateDisk.formalLaurentExpand k r hr)).map Polynomial.C := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (TateDisk.formalLaurentExpand F r hr (C i j))).map E =
      Polynomial.C (TateDisk.formalLaurentExpand k r hr (U i j))
    exact (Polynomial.map_C E).trans (congrArg Polynomial.C
      ((formalCoverFieldMap_expansion e hr (C i j)).trans
        (congrArg (TateDisk.formalLaurentExpand k r hr) (hCU i j))))
  have hEq₀ : Y₀.val.map (formalLaurentLogDerivation q) +
      Y₀.val * Matrix.diagonal (fun _ => algebraMap k (B k) (e 0)) =
      β.mapMatrix ((C₀.map (TateDisk.formalLaurentExpand F q hq)).map Polynomial.C) * Y₀.val := by
    rw [hMap hq C₀ U₀ hMap₀, map_zero e, map_zero (algebraMap k (B k)), Matrix.diagonal_zero, mul_zero, add_zero]
    exact hY₀
  have hEqInf : Yinf.val.map (formalInfinityLaurentLogDerivation qi) +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) (e (phase' j))) =
      β.mapMatrix ((Cinf.map (TateDisk.formalLaurentExpand F qi hqi)).map Polynomial.C) * Yinf.val := by
    rw [hMap hqi Cinf Uinf hMapInf]
    exact hYinf
  have hDeck {r : ℕ} (v : Fˣ) (a : kˣ) (ha : e (v : F) = (a : k)) (u : ι → Fin r)
      (Y : (Matrix ι ι (B k))ˣ)
      (h : Y.val.map (formalLogRescale a) =
        Y.val * Matrix.diagonal (fun j => algebraMap k (B k) ((a : k) ^ (u j).val))) :
      Y.val.map (formalLogRescale (Units.map e.toMonoidHom v)) =
        Y.val * Matrix.diagonal (fun j => algebraMap k (B k) (e ((v : F) ^ (u j).val))) := by
    have hu : Units.map e.toMonoidHom v = a := Units.ext ha
    rw [hu]
    simp only [map_pow e, ha]
    exact h
  obtain ⟨Z₀, hZ₀, hOrigin, hZD₀⟩ := exists_deckFrameEquation_over_coefficientField F ζ'
    (formalLaurentLogDerivation q) (formalLaurentLogDerivation q)
    ((C₀.map (TateDisk.formalLaurentExpand F q hq)).map Polynomial.C) (fun _ => 0) (fun j => (w j).val)
    Y₀ (formalCoverFieldMap_euler e q) hEq₀ (hDeck ζ' ζ rfl w Y₀ hD₀) h₀
  obtain ⟨Zinf, hZinf, hInf, hZDinf⟩ := exists_deckFrameEquation_over_coefficientField F ζi'
    (formalInfinityLaurentLogDerivation qi) (formalInfinityLaurentLogDerivation qi)
    ((Cinf.map (TateDisk.formalLaurentExpand F qi hqi)).map Polynomial.C) phase' (fun j => (wi j).val)
    Yinf (formalCoverFieldMap_atInfinity e qi) hEqInf (hDeck ζi' ζi rfl wi Yinf hDinf) hi
  rw [map_zero (algebraMap F (B F)), Matrix.diagonal_zero, mul_zero, add_zero] at hOrigin
  exact ⟨A', phase', ζ', ζi', Z₀, Zinf, hA', fun _ => rfl, Units.ext rfl, Units.ext rfl,
    hζ' ζ' ζ rfl hζ, hζ' ζi' ζi rfl hζi, hZ₀, hZinf, hOrigin, hZD₀, hInf, hZDinf⟩

set_option maxHeartbeats 2200000 in
/-- Both local frames, their deck generators, and the connection have a
single finite coefficient field with the same literal differential equations. -/
theorem exists_numberFieldCoverDeckFrames
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (w : ι → Fin q) (wi : ι → Fin qi)
    (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k)
    (Y₀ Yinf : (Matrix ι ι (B k))ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζ : k) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζi : k) ^ (wi j).val))) :
    ∃ (F : IntermediateField ℚ k) (A' : Matrix ι ι (LaurentPolynomial F)) (phase' : ι → F)
      (ζ' ζi' : Fˣ) (Z₀ Zinf : (Matrix ι ι (B F))ˣ),
      FiniteDimensional ℚ F ∧
      (∀ i j, mapLaurentPolynomialCoefficients F.toSubfield.subtype (A' i j) = A i j) ∧
      (∀ j, F.toSubfield.subtype (phase' j) = phase j) ∧
      Units.map F.toSubfield.subtype.toMonoidHom ζ' = ζ ∧
      Units.map F.toSubfield.subtype.toMonoidHom ζi' = ζi ∧
      IsPrimitiveRoot (ζ' : F) q ∧ IsPrimitiveRoot (ζi' : F) qi ∧
      (stage38_logMap F.toSubfield.subtype).mapMatrix Z₀.val = Y₀.val ∧
      (stage38_logMap F.toSubfield.subtype).mapMatrix Zinf.val = Yinf.val ∧
      (matrixDerivative (formalLaurentLogDerivation q) Z₀.val =
        (((single (1 : ℤ) (1 : F) • (A'.map laurentPolynomialToSeries)ᵀ).map
          (TateDisk.formalLaurentExpand F q hq)).map Polynomial.C) * Z₀.val) ∧
      (Z₀.val.map (formalLogRescale ζ') =
        Z₀.val * Matrix.diagonal (fun j => algebraMap F (B F) ((ζ' : F) ^ (w j).val))) ∧
      (matrixDerivative (formalInfinityLaurentLogDerivation qi) Zinf.val +
        Zinf.val * Matrix.diagonal (fun j => algebraMap F (B F) (phase' j)) =
          ((A'ᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand F qi hqi)).map
            Polynomial.C * Zinf.val) ∧
      Zinf.val.map (formalLogRescale ζi') =
        Zinf.val * Matrix.diagonal (fun j => algebraMap F (B F) ((ζi' : F) ^ (wi j).val)) := by
  obtain ⟨F₀, hF₀, hCoeff₀⟩ := exists_finiteCoefficientField_of_coverOriginFrame hq A Y₀.val hY₀
  obtain ⟨Finf, hFinf, hCoeffInf⟩ := exists_finiteCoefficientField_of_coverInfinityFrame hqi A phase Yinf.val hYinf
  letI : FiniteDimensional ℚ F₀ := hF₀
  letI : FiniteDimensional ℚ Finf := hFinf
  obtain ⟨F, hF, hFA, hPhase, hz, hzi, h₀, hi⟩ :=
    exists_commonFiniteCoverCoefficientField F₀ Finf A Y₀.val Yinf.val phase ζ ζi hCoeff₀ hCoeffInf
  obtain ⟨A', phase', ζ', ζi', Z₀, Zinf, hFields⟩ :=
    exists_coverDeckFrames_over_coefficientField hq hqi ζ ζi hζ hζi w wi A phase Y₀ Yinf
      hY₀ hD₀ hYinf hDinf F hFA hPhase hz hzi h₀ hi
  exact ⟨F, A', phase', ζ', ζi', Z₀, Zinf, hF, hFields⟩

set_option maxHeartbeats 850000 in
/-- The reflected frames give the ranked Fourier source over their common
number field, keeping the coefficients of the original origin frame. -/
theorem exists_numberFieldRankedFourierSource_of_coverDeckFrames
    {q qi : ℕ} (hq : 0 < q) (hqi : 0 < qi)
    (ζ ζi : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q) (hζi : IsPrimitiveRoot (ζi : k) qi)
    (w : ι → Fin q) (wi : ι → Fin qi)
    (A : Matrix ι ι (LaurentPolynomial k)) (phase : ι → k)
    (Y₀ Yinf : (Matrix ι ι (B k))ˣ)
    (hY₀ : matrixDerivative (formalLaurentLogDerivation q) Y₀.val =
      (((single (1 : ℤ) (1 : k) • (A.map laurentPolynomialToSeries)ᵀ).map
        (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C) * Y₀.val)
    (hD₀ : Y₀.val.map (formalLogRescale ζ) =
      Y₀.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζ : k) ^ (w j).val)))
    (hYinf : matrixDerivative (formalInfinityLaurentLogDerivation qi) Yinf.val +
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) (phase j)) =
        ((Aᵀ.map laurentPolynomialToSeriesAtInfinity).map (TateDisk.formalLaurentExpand k qi hqi)).map
          Polynomial.C * Yinf.val)
    (hDinf : Yinf.val.map (formalLogRescale ζi) =
      Yinf.val * Matrix.diagonal (fun j => algebraMap k (B k) ((ζi : k) ^ (wi j).val))) :
    ∃ (F : IntermediateField ℚ k) (A' : Matrix ι ι (LaurentPolynomial F)) (p : Matrix ι ι (B F)) (c : ℚ),
      FiniteDimensional ℚ F ∧
      (∀ i j, mapLaurentPolynomialCoefficients F.toSubfield.subtype (A' i j) = A i j) ∧
      (∀ i j d n, F.toSubfield.subtype (((p i j).coeff d).coeff n) =
        ((Y₀.val i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) ∧
      IsUnit (p.map fun f => f.coeff 0) ∧
      (∀ a : Fin q, ∀ r : ℤ, (a.val : ℚ) / (q : ℚ) + c ≠ (r : ℚ)) ∧
      (FiniteDimensional (RatFunc F) (RationalFourierSpace (fourierKummerTwist (c : F) A')) ∧
        Module.finrank (RatFunc F) (RationalFourierSpace (fourierKummerTwist (c : F) A')) = Fintype.card ι) ∧
      ∀ j i, generalizedLogOrdinaryDerivative ((((w j).val : ℚ) / (q : ℚ) + c : ℚ) : F)
          (logPolynomialToCoefficientSeries (p i j)) =
        ((fun l => logPolynomialToCoefficientSeries (p l j)) ᵥ*
          (fourierKummerTwist (c : F) A').map logLaurentPolynomialEmbedding) i := by
  obtain ⟨F, A', phase', ζ', ζi', Z₀, Zinf, hF, hA', _, _, _, hζ', hζi',
    hZ₀, _, hOrigin, hZD₀, hInf, hZDinf⟩ :=
    exists_numberFieldCoverDeckFrames hq hqi ζ ζi hζ hζi w wi A phase Y₀ Yinf hY₀ hD₀ hYinf hDinf
  obtain ⟨p, c, hp, hp₀, hc, hRank, hSource⟩ := exists_rankedFourierSource_of_coverDeckFrames hq hqi ζ' ζi'
    hζ' hζi' w wi A' phase' Z₀ Zinf hOrigin hZD₀ hInf hZDinf
  refine ⟨F, A', p, c, hF, hA', ?_, hp₀, hc, hRank, hSource⟩
  intro i j d n
  rw [hp]
  have h := congrArg (fun M : Matrix ι ι (B k) => ((M i j).coeff d).coeff ((q : ℤ) * n + (w j).val)) hZ₀
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, stage38_logMap_coeff] using h

end EValuesFactorization
