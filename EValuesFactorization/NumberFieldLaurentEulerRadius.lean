import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Radius comparison in the original regular-singular coordinate. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 2400000 in
/-- The two-sided comparison holds for a cleared Euler system, including
nonzero residue at the center. The associated ordinary clearing is `TX`. -/
theorem finitePlace_laurent_euler_radius_comparison
    (v : FinitePlace K) (T : K[X]) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : (T * X).natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (hT₀ : ‖(finitePlacePolynomial v T).coeff 0‖₊ = 1)
    (hT : ∀ n, ‖(finitePlacePolynomial v T).coeff n‖₊ ≤ 1)
    (hInt : ∀ a ∈ M.charpoly.roots, v a ≤ 1) :
    0 < numberFieldLaurentOrdinaryRadius Y v ∧
      0 < numberFieldConnectionGenericRadius (T * X) U v ∧
      numberFieldLaurentOrdinaryDefect Y v ≤
        (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) * numberFieldConnectionDefect (T * X) U v ∧
      numberFieldConnectionDefect (T * X) U v ≤ (1 + (D : ℝ)) * numberFieldLaurentOrdinaryDefect Y v := by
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
  let S := Tᵥ * X
  let R : ℝ≥0∞ := min 1 (min (matrixLaurentRadius Z)
    (matrixLaurentRadius (↑Yᵥ⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) L⸨X⸩)))
  let G := gaussPointMatrixCappedRadius S Uᵥ 0
  haveI : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩
  have hEq : eT Tᵥ • (Z.map laurentEuler + Z * eM.mapMatrix Mᵥ) = eT.mapMatrix Uᵥ * Z := by
    have h := map_clearedLaurentEuler_equation f T U _ M 0 (by
      simpa only [single_zero_one, one_smul] using hY)
    simpa only [single_zero_one, one_smul] using h
  obtain ⟨hSplitᵥ, hRatᵥ, hIntᵥ⟩ := finitePlace_split_rational_integral_residue v M hSplit hRat hInt
  obtain ⟨hRpos, hLower⟩ :=
    laurentOrdinaryRadius_pos_and_log_defect_le_of_cleared_integral_euler p Tᵥ Uᵥ hT₀ hT
      Yᵥ Mᵥ hEq hSplitᵥ hIntᵥ hRatᵥ
  have hTNe : Tᵥ ≠ 0 := fun h => by have h₀ : ‖Tᵥ.coeff 0‖₊ = 1 := hT₀; simp [h] at h₀
  have hSNe : S ≠ 0 := mul_ne_zero hTNe X_ne_zero
  have hMappedT : finitePlacePolynomial v (T * X) = S := by
    change (T * X).map f = T.map f * X
    rw [Polynomial.map_mul, Polynomial.map_X]
  have hR₁ : R ≤ 1 := min_le_left _ _
  have hRfin : R ≠ ⊤ := (hR₁.trans_lt ENNReal.one_lt_top).ne
  have hOrdPos : 0 < R.toReal := ENNReal.toReal_pos hRpos.ne' hRfin
  have hOrd₁ : R.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hR₁
  have hRadius : ENNReal.ofReal R.toReal ≤ matrixLaurentRadius Z :=
    ENNReal.ofReal_toReal_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hDet : Z.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp Yᵥ.isUnit)
  have hX : eT (Polynomial.X : L[X]) = single (1 : ℤ) (1 : L) := by
    rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, ofPowerSeries_X]
  have hScale : eT S = single (1 : ℤ) (1 : L) * eT Tᵥ := by
    change eT (Tᵥ * X) = _
    rw [map_mul, hX, mul_comm]
  have hMMap : (algebraMap L L⸨X⸩).mapMatrix Mᵥ = eM.mapMatrix Mᵥ :=
    Matrix.ext fun i j => LaurentSeries.algebraMap_apply L (Mᵥ i j)
  have hUpperEuler : eT S • Z.map laurentEuler =
      single (1 : ℤ) (1 : L) • (eT.mapMatrix Uᵥ * Z) -
        eT S • (Z * (algebraMap L L⸨X⸩).mapMatrix Mᵥ) := by
    apply eq_sub_of_add_eq
    rw [← smul_add, hMMap, hScale, mul_smul, hEq]
  have hDegT : S.natDegree ≤ D := hMappedT ▸ Polynomial.natDegree_map_le.trans hTDegree
  have hDegU (i j : Fin (d + 1)) : (Uᵥ i j).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans (hUDegree i j)
  obtain ⟨hGenPos, hUpper⟩ :=
    log_ordinary_generic_matrix_radius_defect_le_of_regularSingular_laurent p S hSNe Uᵥ
      D hDegT hDegU Mᵥ hSplitᵥ hIntᵥ Z hDet hUpperEuler
      hOrdPos (y := 0) (Real.log_nonpos hOrdPos.le hOrd₁) hRadius
  rw [Real.exp_zero, one_div, Real.log_inv, one_div, Real.log_inv] at hUpper
  have hG₁ : G ≤ 1 := by
    unfold G gaussPointMatrixCappedRadius
    simpa only [Real.exp_zero, ENNReal.ofReal_one] using (min_le_left (ENNReal.ofReal (Real.exp 0)) _)
  have hGen₁ : G.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hG₁
  have defect_eq {r : ℝ} (h : 0 < r) (h₁ : r ≤ 1) : radiusDefect 1 r = -Real.log r := by
    rw [radiusDefect, one_div, Real.log_inv, max_eq_right (neg_nonneg.mpr (Real.log_nonpos h.le h₁))]
  have hGen : numberFieldConnectionGenericRadius (T * X) U v = G.toReal := by
    unfold numberFieldConnectionGenericRadius G
    rw [hMappedT]
  rw [show numberFieldLaurentOrdinaryRadius Y v = R.toReal from rfl, hGen]
  change 0 < R.toReal ∧ 0 < G.toReal ∧
    radiusDefect 1 R.toReal ≤ _ * numberFieldConnectionDefect (T * X) U v ∧
    numberFieldConnectionDefect (T * X) U v ≤ _ * radiusDefect 1 R.toReal
  unfold numberFieldConnectionDefect
  rw [hGen, defect_eq hOrdPos hOrd₁, defect_eq hGenPos hGen₁]
  exact ⟨hOrdPos, hGenPos, hLower, hUpper⟩

/-- Good-place radius comparison for the original regular-singular system. -/
theorem exists_finitePlace_laurent_euler_radius_comparison
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : (T * X).natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    ∃ exceptional : Finset (FinitePlace K), ∀ v ∉ exceptional,
      0 < numberFieldLaurentOrdinaryRadius Y v ∧
      0 < numberFieldConnectionGenericRadius (T * X) U v ∧
      numberFieldLaurentOrdinaryDefect Y v ≤
        (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ) * numberFieldConnectionDefect (T * X) U v ∧
      numberFieldConnectionDefect (T * X) U v ≤ (1 + (D : ℝ)) * numberFieldLaurentOrdinaryDefect Y v := by
  obtain ⟨exceptional, hGood⟩ := exists_finitePlace_good_laurent_clearing T hT₀ M
  refine ⟨exceptional, fun v hv => ?_⟩
  obtain ⟨h₀, hT, hInt⟩ := hGood v hv
  exact finitePlace_laurent_euler_radius_comparison v T U D hTDegree hUDegree Y M hY hSplit hRat h₀ hT hInt

end EValuesFactorization
