import EValuesFactorization.LaurentClearedRadiusComparison
import EValuesFactorization.NumberFieldLaurentGoodPlaces

/-! Two-sided radius comparison for a number-field Laurent reduction. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- The original Laurent matrix unit with coefficients sent to the finite-place
completion. Its inverse is the coefficientwise image of the original inverse. -/
def finitePlaceLaurentUnit (v : FinitePlace K) (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) :
    (Matrix (Fin d) (Fin d) (FinitePlacePadicCompletion v)⸨X⸩)ˣ :=
  Units.map (laurentSeriesMap (finitePlacePadicEmbedding v)).mapMatrix.toMonoidHom Y

@[simp]
theorem finitePlaceLaurentUnit_coeff (v : FinitePlace K) (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (i j : Fin d) (n : ℤ) :
    ((↑(finitePlaceLaurentUnit v Y) : Matrix (Fin d) (Fin d) (FinitePlacePadicCompletion v)⸨X⸩)
      i j).coeff n = finitePlacePadicEmbedding v (((↑Y : Matrix (Fin d) (Fin d) K⸨X⸩) i j).coeff n) :=
  rfl

@[simp]
theorem finitePlaceLaurentUnit_inv (v : FinitePlace K) (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) :
    (finitePlaceLaurentUnit v Y)⁻¹ = finitePlaceLaurentUnit v Y⁻¹ := by
  apply Units.ext
  rfl

/-- The radius common to the Laurent matrix and its inverse, capped at the
unit radius. -/
def numberFieldLaurentOrdinaryRadius (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (v : FinitePlace K) : ℝ :=
  let Yᵥ := finitePlaceLaurentUnit v Y
  (min 1 (min (matrixLaurentRadius (↑Yᵥ : Matrix (Fin d) (Fin d) (FinitePlacePadicCompletion v)⸨X⸩))
    (matrixLaurentRadius (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) (FinitePlacePadicCompletion v)⸨X⸩)))).toReal

/-- The ordinary defect of the original Laurent matrix and its inverse at a finite place. -/
def numberFieldLaurentOrdinaryDefect (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (v : FinitePlace K) : ℝ :=
  radiusDefect 1 (numberFieldLaurentOrdinaryRadius Y v)

private theorem radiusDefect_eq_neg_log_of_pos_le_one {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    radiusDefect 1 a = -Real.log a := by
  rw [radiusDefect, one_div, Real.log_inv, max_eq_right (neg_nonneg.mpr (Real.log_nonpos ha.le ha₁))]

private theorem polynomialMapMatrix_X_smul_mul {L : Type*} [Field L]
    (U : Matrix (Fin d) (Fin d) L[X]) (Z : Matrix (Fin d) (Fin d) L⸨X⸩) :
    (algebraMap L[X] L⸨X⸩).mapMatrix ((Polynomial.X : L[X]) • U) * Z =
      single (1 : ℤ) (1 : L) • ((algebraMap L[X] L⸨X⸩).mapMatrix U * Z) := by
  have hX : algebraMap L[X] L⸨X⸩ (Polynomial.X : L[X]) = single (1 : ℤ) (1 : L) := by
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, ofPowerSeries_X]
  have hMap : (algebraMap L[X] L⸨X⸩).mapMatrix ((Polynomial.X : L[X]) • U) =
      single (1 : ℤ) (1 : L) • (algebraMap L[X] L⸨X⸩).mapMatrix U := by
    apply Matrix.ext
    intro i j
    change (algebraMap L[X] L⸨X⸩) (Polynomial.X * U i j) =
      single (1 : ℤ) (1 : L) * (algebraMap L[X] L⸨X⸩) (U i j)
    rw [map_mul, hX]
  rw [hMap, Matrix.smul_mul]

set_option maxHeartbeats 2600000 in
/-- At a good finite place, the original Laurent frame and the actual
ordinary generic connection have positive radii and comparable defects. -/
theorem finitePlace_laurent_radius_comparison
    (v : FinitePlace K) (T : K[X]) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀))
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (hT₀ : ‖(finitePlacePolynomial v T).coeff 0‖₊ = 1)
    (hT : ∀ n, ‖(finitePlacePolynomial v T).coeff n‖₊ ≤ 1)
    (hInt : ∀ a ∈ M.charpoly.roots, v a ≤ 1) :
    0 < numberFieldLaurentOrdinaryRadius Y v ∧
      0 < numberFieldConnectionGenericRadius T U v ∧
      numberFieldLaurentOrdinaryDefect Y v ≤
        (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) * numberFieldConnectionDefect T U v ∧
      numberFieldConnectionDefect T U v ≤ (1 + (D : ℝ)) * numberFieldLaurentOrdinaryDefect Y v := by
  let L := FinitePlacePadicCompletion v
  let p := finitePlaceRationalPrime v
  let f := finitePlacePadicEmbedding v
  let Tᵥ := finitePlacePolynomial v T
  let Uᵥ := finitePlacePolynomialMatrix v U
  let Yᵥ := finitePlaceLaurentUnit v Y
  let Z : Matrix (Fin (d + 1)) (Fin (d + 1)) L⸨X⸩ := Yᵥ
  let Mᵥ := f.mapMatrix M
  let eT := algebraMap L[X] L⸨X⸩
  let eM : L →+* L⸨X⸩ := HahnSeries.C
  let R : ℝ≥0∞ := min 1 (min (matrixLaurentRadius Z)
    (matrixLaurentRadius (↑Yᵥ⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) L⸨X⸩)))
  let G := gaussPointMatrixCappedRadius Tᵥ Uᵥ 0
  haveI : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩
  have hCleared : eT Tᵥ • (Z.map laurentEuler + Z * eM.mapMatrix Mᵥ) =
      single (1 : ℤ) (1 : L) • (eT.mapMatrix Uᵥ * Z) :=
    map_clearedLaurentEuler_equation f T U _ M 1 hY
  have hEuler : ofPowerSeries ℤ L (Tᵥ : L⟦X⟧) • (Z.map laurentEuler + Z * eM.mapMatrix Mᵥ) =
      ((ofPowerSeries ℤ L).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix
        ((Polynomial.X : L[X]) • Uᵥ) * Z := by
    change eT Tᵥ • (Z.map laurentEuler + Z * eM.mapMatrix Mᵥ) =
      eT.mapMatrix ((Polynomial.X : L[X]) • Uᵥ) * Z
    exact hCleared.trans (polynomialMapMatrix_X_smul_mul (L := L) Uᵥ Z).symm
  obtain ⟨hSplitᵥ, hRatᵥ, hIntᵥ⟩ := finitePlace_split_rational_integral_residue v M hSplit hRat hInt
  obtain ⟨hRpos, hLower⟩ :=
    laurentOrdinaryRadius_pos_and_log_defect_le_of_cleared_integral_euler p Tᵥ
      ((Polynomial.X : L[X]) • Uᵥ) hT₀ hT Yᵥ Mᵥ hEuler hSplitᵥ hIntᵥ hRatᵥ
  have hTNe : Tᵥ ≠ 0 := fun h => by
    have h₀ : ‖Tᵥ.coeff 0‖₊ = 1 := hT₀
    simp [h] at h₀
  rw [← gaussPointMatrixCappedRadius_eq_clearing_mul 0 Tᵥ Polynomial.X hTNe Polynomial.X_ne_zero Uᵥ]
    at hLower
  have hR₁ : R ≤ 1 := min_le_left _ _
  have hRfin : R ≠ ⊤ := (hR₁.trans_lt ENNReal.one_lt_top).ne
  have hOrdPos : 0 < R.toReal := ENNReal.toReal_pos hRpos.ne' hRfin
  have hOrd₁ : R.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hR₁
  have hRadius : ENNReal.ofReal R.toReal ≤ matrixLaurentRadius Z :=
    ENNReal.ofReal_toReal_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDet : Z.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp Yᵥ.isUnit)
  have hUpperEuler : eT Tᵥ • Z.map laurentEuler =
      single (1 : ℤ) (1 : L) • (eT.mapMatrix Uᵥ * Z) -
        eT Tᵥ • (Z * (algebraMap L L⸨X⸩).mapMatrix Mᵥ) := by
    have hMMap : (algebraMap L L⸨X⸩).mapMatrix Mᵥ = eM.mapMatrix Mᵥ :=
      Matrix.ext fun i j => LaurentSeries.algebraMap_apply L (Mᵥ i j)
    rw [hMMap]
    rw [smul_add] at hCleared
    exact eq_sub_of_add_eq hCleared
  have hDegT : Tᵥ.natDegree ≤ D := Polynomial.natDegree_map_le.trans hTDegree
  have hDegU (i j : Fin (d + 1)) : (Uᵥ i j).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans (hUDegree i j)
  obtain ⟨hGenPos, hUpper⟩ :=
    log_ordinary_generic_matrix_radius_defect_le_of_regularSingular_laurent p Tᵥ hTNe Uᵥ
      D hDegT hDegU Mᵥ hSplitᵥ hIntᵥ Z hDet hUpperEuler
      hOrdPos (y := 0) (Real.log_nonpos hOrdPos.le hOrd₁) hRadius
  rw [Real.exp_zero, one_div, Real.log_inv, one_div, Real.log_inv] at hUpper
  have hGen₁ : G.toReal ≤ 1 := by
    have hG₁ : G ≤ 1 := by
      unfold G gaussPointMatrixCappedRadius
      simpa only [Real.exp_zero, ENNReal.ofReal_one] using
        (min_le_left (ENNReal.ofReal (Real.exp 0)) _)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hG₁
  change 0 < R.toReal ∧ 0 < G.toReal ∧
    radiusDefect 1 R.toReal ≤ _ * radiusDefect 1 G.toReal ∧
    radiusDefect 1 G.toReal ≤ _ * radiusDefect 1 R.toReal
  rw [radiusDefect_eq_neg_log_of_pos_le_one hOrdPos hOrd₁,
    radiusDefect_eq_neg_log_of_pos_le_one hGenPos hGen₁]
  exact ⟨hOrdPos, hGenPos, hLower, hUpper⟩

/-- Both radius comparisons hold outside one finite set of actual places,
for the original number-field Laurent reduction. -/
theorem exists_finitePlace_laurent_radius_comparison
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀))
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional,
      0 < numberFieldLaurentOrdinaryRadius Y v ∧
        0 < numberFieldConnectionGenericRadius T U v ∧
        numberFieldLaurentOrdinaryDefect Y v ≤
          (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) * numberFieldConnectionDefect T U v ∧
        numberFieldConnectionDefect T U v ≤ (1 + (D : ℝ)) * numberFieldLaurentOrdinaryDefect Y v := by
  obtain ⟨exceptional, hGood⟩ := exists_finitePlace_good_laurent_clearing T hT₀ M
  refine ⟨exceptional, fun v hv => ?_⟩
  obtain ⟨h₀, hT, hInt⟩ := hGood v hv
  exact finitePlace_laurent_radius_comparison v T U D hTDegree hUDegree Y M hY hSplit hRat h₀ hT hInt

end EValuesFactorization
