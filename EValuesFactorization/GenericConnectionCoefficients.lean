import EValuesFactorization.CompletedGaussPoint
import EValuesFactorization.ConnectionNumeratorDegree
import EValuesFactorization.GaussRadiusGrowth
import Mathlib.Analysis.Analytic.RadiusLiminf
import OrdinaryPointFundamentalCoefficients

/-! Identification of the actual generic formal matrix with the pinned divided
polynomial connection coefficients. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

section PolynomialBaseChange

variable {K L : Type*} [Field K] [Field L] {r : ℕ}

private theorem polynomialConnectionSequence_mapCoeff (φ : K →+* L)
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) :
    ∀ n i j, (polynomialConnectionSequence T U n i j).map φ =
      polynomialConnectionSequence (T.map φ) (U.map (Polynomial.map φ)) n i j := by
  intro n
  induction n with
  | zero =>
      intro i j
      simp only [polynomialConnectionSequence, Matrix.one_apply]
      split_ifs <;> simp
  | succ n ih =>
      intro i j
      rw [polynomialConnectionSequence, polynomialConnectionSequence]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
        ← Polynomial.derivative_map, Polynomial.map_sum, Matrix.map_apply, ih]

private theorem dividedPolynomialConnectionSequence_mapCoeff [CharZero K] [CharZero L]
    (φ : K →+* L) (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (n : ℕ) (i j : Fin r) :
    (dividedPolynomialConnectionSequence T U n i j).map φ =
      dividedPolynomialConnectionSequence (T.map φ) (U.map (Polynomial.map φ)) n i j := by
  rw [dividedPolynomialConnectionSequence, dividedPolynomialConnectionSequence,
    Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_natCast, polynomialConnectionSequence_mapCoeff]

end PolynomialBaseChange

section GenericCoefficients

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {r : ℕ} {ρ : ℝ≥0}

private def asGaussRational (hρ : 0 < ρ) (c : RatFunc K) : GaussRationalField K hρ :=
  c

/-- Inclusion of the rational function field in its Gauss completion. -/
def completedGaussEmbed (hρ : 0 < ρ) : RatFunc K →+* CompletedGaussField K hρ :=
  (UniformSpace.Completion.coeRingHom : GaussRationalField K hρ →+* CompletedGaussField K hρ)

omit [CharZero K] in
private theorem eval_map_completedGaussPoint (hρ : 0 < ρ) (P : K[X]) :
    (P.map (algebraMap K (CompletedGaussField K hρ))).eval (CompletedGaussField.point hρ) =
      completedGaussEmbed hρ (algebraMap K[X] (RatFunc K) P) := by
  let F : K[X] →ₐ[K] CompletedGaussField K hρ :=
    { (completedGaussEmbed hρ).comp (algebraMap K[X] (RatFunc K)) with
      commutes' := fun c => by
        change completedGaussEmbed hρ (algebraMap K[X] (RatFunc K) (Polynomial.C c)) =
          algebraMap K (CompletedGaussField K hρ) c
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
        rfl }
  have hX : F Polynomial.X = CompletedGaussField.point (K := K) hρ := by
    change completedGaussEmbed hρ (algebraMap K[X] (RatFunc K) Polynomial.X) = _
    rw [RatFunc.algebraMap_X]
    rfl
  rw [Polynomial.eval_map, ← hX]
  exact Polynomial.eval₂_algebraMap_X P F

/-- The pinned normalized ordinary formal fundamental matrix, at the actual
generic point of the completed Gauss field. -/
def gaussPointFundamentalMatrix (hρ : 0 < ρ) (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) :
    Matrix (Fin r) (Fin r) (CompletedGaussField K hρ)⟦X⟧ :=
  let φ := algebraMap K (CompletedGaussField K hρ)
  formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map φ) (U.map (Polynomial.map φ))
    (CompletedGaussField.point hρ))

/-- The actual generic Taylor coefficients are the prescribed divided polynomials
evaluated over the Gauss field, with no change of the original clearing. -/
theorem coeff_gaussPointFundamentalMatrix (hρ : 0 < ρ)
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (n : ℕ) (i j : Fin r) :
    PowerSeries.coeff (CompletedGaussField K hρ) n (gaussPointFundamentalMatrix hρ T U i j) =
      completedGaussEmbed hρ
        (algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
          algebraMap K[X] (RatFunc K) (T ^ n)) := by
  letI : CharZero (CompletedGaussField K hρ) :=
    charZero_of_injective_algebraMap (algebraMap K (CompletedGaussField K hρ)).injective
  let φ := algebraMap K (CompletedGaussField K hρ)
  let t := CompletedGaussField.point (K := K) hρ
  have hα : (T.map φ).eval t ≠ 0 := by
    change (T.map (algebraMap K (CompletedGaussField K hρ))).eval (CompletedGaussField.point hρ) ≠ 0
    rw [eval_map_completedGaussPoint hρ T]
    apply (_root_.map_ne_zero (completedGaussEmbed hρ)).mpr
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hT
  change PowerSeries.coeff (CompletedGaussField K hρ) n
    (formalFundamentalMatrix (ordinaryPointClearedMatrix (T.map φ) (U.map (Polynomial.map φ)) t) i j) = _
  rw [ordinaryPoint_fundamental_coeff _ _ _ hα, ← dividedPolynomialConnectionSequence_mapCoeff,
    eval_map_completedGaussPoint, eval_map_completedGaussPoint, map_div₀, map_pow, map_pow]

private theorem powerSeriesRadius_eq_coeff_liminf {F : Type*} [NontriviallyNormedField F] (f : F⟦X⟧) :
    powerSeriesRadius f = Filter.liminf (fun n =>
      (1 / (‖PowerSeries.coeff F n f‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) Filter.atTop := by
  change (FormalMultilinearSeries.ofScalars F fun n => PowerSeries.coeff F n f).radius = _
  rw [FormalMultilinearSeries.radius_eq_liminf]
  congr 1
  funext n
  have h : ‖FormalMultilinearSeries.ofScalars F (fun j => PowerSeries.coeff F j f) n‖₊ =
      ‖PowerSeries.coeff F n f‖₊ :=
    NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm F _ n)
  rw [h]

/-- Passing to the completed generic field does not change the norm-defined
radius of the exact rational coefficient sequence. -/
theorem gaussPointFundamentalMatrix_entry_cappedRadius
    (x : ℝ) (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X]) (i j : Fin r) :
    let hρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
    let c (n : ℕ) := algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
      algebraMap K[X] (RatFunc K) (T ^ n)
    min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius (gaussPointFundamentalMatrix hρ T U i j)) =
      gaussSeriesCappedRadius c x := by
  let hρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  let c (n : ℕ) := algebraMap K[X] (RatFunc K) (dividedPolynomialConnectionSequence T U n i j) /
    algebraMap K[X] (RatFunc K) (T ^ n)
  change min (ENNReal.ofReal (Real.exp x)) (powerSeriesRadius (gaussPointFundamentalMatrix hρ T U i j)) =
    min (ENNReal.ofReal (Real.exp x))
      (FormalMultilinearSeries.ofScalars (GaussRationalField K hρ)
        (fun n => asGaussRational hρ (c n))).radius
  rw [powerSeriesRadius_eq_coeff_liminf, FormalMultilinearSeries.radius_eq_liminf]
  congr 2
  funext n
  have h : ‖FormalMultilinearSeries.ofScalars (GaussRationalField K hρ)
      (fun j => asGaussRational hρ (c j)) n‖₊ = ‖asGaussRational hρ (c n)‖₊ :=
    NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm _ _ _)
  rw [coeff_gaussPointFundamentalMatrix hρ T hT U, h]
  change 1 / (↑(‖(↑(asGaussRational hρ (c n)) : CompletedGaussField K hρ)‖₊ ^
    (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞) = _
  rw [UniformSpace.Completion.nnnorm_coe]

/-- The capped radius of the actual normalized generic fundamental matrix. -/
def gaussPointMatrixCappedRadius (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (x : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.exp x)) (matrixPowerSeriesRadius
    (gaussPointFundamentalMatrix (Real.toNNReal_pos.mpr (Real.exp_pos x)) T U))

/-- For the actual normalized generic matrix, the upper radius-defect estimate
uses only the chosen clearing's degrees and solubility inside the ordinary radius. -/
theorem log_ordinary_generic_matrix_radius_defect_le
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin r) (Fin r) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    {Rord y : ℝ} (hOrd : 0 < Rord) (hOrdLe : Real.log Rord ≤ y)
    (hSoluble : ∀ x < Real.log Rord,
      gaussPointMatrixCappedRadius T U x = ENNReal.ofReal (Real.exp x)) :
    let Rgen := (gaussPointMatrixCappedRadius T U y).toReal
    0 < Rgen ∧ Real.log (Real.exp y / Rgen) ≤ (1 + (D : ℝ)) * Real.log (Real.exp y / Rord) := by
  let g (x : ℝ) := gaussPointFundamentalMatrix (Real.toNNReal_pos.mpr (Real.exp_pos x)) T U
  let d := Real.log Rord - (D : ℝ) * (y - Real.log Rord)
  let B := ENNReal.ofReal (Real.exp d)
  have hB (i j : Fin r) :
      B ≤ min (ENNReal.ofReal (Real.exp y)) (powerSeriesRadius (g y i j)) := by
    rw [gaussPointFundamentalMatrix_entry_cappedRadius y T hT U]
    let P (n : ℕ) := dividedPolynomialConnectionSequence T U n i j
    let Q (n : ℕ) := T ^ n
    have hInner (x : ℝ) (hx : x < Real.log Rord) :
        gaussSeriesCappedRadius
          (fun n => algebraMap K[X] (RatFunc K) (P n) / algebraMap K[X] (RatFunc K) (Q n)) x =
          ENNReal.ofReal (Real.exp x) := by
      rw [← gaussPointFundamentalMatrix_entry_cappedRadius x T hT U]
      apply le_antisymm (min_le_left _ _)
      refine le_min le_rfl ?_
      have h := le_of_eq (hSoluble x hx).symm
      have hM : ENNReal.ofReal (Real.exp x) ≤ matrixPowerSeriesRadius (g x) :=
        h.trans (min_le_right _ _)
      exact hM.trans (matrixPowerSeriesRadius_le_entry _ _ _)
    have h := log_ordinary_generic_radius_defect_le_of_numeratorDegree P Q
      (fun n => pow_ne_zero n hT) D
      (fun n => natDegree_dividedPolynomialConnectionSequence_le T U D hTDegree hUDegree n i j)
      hOrd hOrdLe hInner
    let R := gaussSeriesCappedRadius
      (fun n => algebraMap K[X] (RatFunc K) (P n) / algebraMap K[X] (RatFunc K) (Q n)) y
    have hFinite : R ≠ ⊤ := by
      unfold R gaussSeriesCappedRadius
      exact ne_of_lt ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)
    change ENNReal.ofReal (Real.exp d) ≤ R
    apply (ENNReal.ofReal_le_iff_le_toReal hFinite).mpr
    rw [← Real.exp_log h.1]
    apply Real.exp_le_exp.mpr
    have hg := h.2
    rw [Real.log_div (Real.exp_pos y).ne' h.1.ne', Real.log_div (Real.exp_pos y).ne' hOrd.ne',
      Real.log_exp] at hg
    dsimp [d]
    linarith only [hg]
  have hLower : B ≤ gaussPointMatrixCappedRadius T U y := by
    refine le_min ?_ (le_iInf fun i => le_iInf fun j => (hB i j).trans (min_le_right _ _))
    have hd : d ≤ y := by
      dsimp [d]
      exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg D) (sub_nonneg.mpr hOrdLe))).trans hOrdLe
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hd)
  let R := gaussPointMatrixCappedRadius T U y
  have hFinite : R ≠ ⊤ := by
    unfold R gaussPointMatrixCappedRadius
    exact ne_of_lt ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)
  have hR : Real.exp d ≤ R.toReal := (ENNReal.ofReal_le_iff_le_toReal hFinite).mp hLower
  have hPos := (Real.exp_pos d).trans_le hR
  refine ⟨hPos, ?_⟩
  have hLog := (Real.log_le_log_iff (Real.exp_pos d) hPos).mpr hR
  rw [Real.log_exp] at hLog
  rw [Real.log_div (Real.exp_pos y).ne' hPos.ne', Real.log_div (Real.exp_pos y).ne' hOrd.ne',
    Real.log_exp]
  change y - Real.log R.toReal ≤ _
  dsimp [d] at hLog
  linarith only [hLog]

end GenericCoefficients
end EValuesFactorization
