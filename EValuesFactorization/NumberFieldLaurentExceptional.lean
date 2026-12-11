import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.NumberFieldLaurentEulerRadius
import EValuesFactorization.PadicExceptionalEulerRadius

/-! Positivity of the original Laurent radius at exceptional finite places. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 1400000 in
/-- Every finite completion has positive ordinary radius for the original
regular-singular Laurent prefactor and its inverse. -/
theorem finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler_of_laurentNumerator
    (v : FinitePlace K) (T : K[X]) (U : Matrix (Fin d) (Fin d) (LaurentPolynomial K))
    (hT₀ : T.coeff 0 ≠ 0) (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (M : Matrix (Fin d) (Fin d) K)
    (hY : let Y₀ : Matrix (Fin d) (Fin d) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        laurentPolynomialToSeries.toRingHom.mapMatrix U * Y₀)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    0 < numberFieldLaurentOrdinaryRadius Y v := by
  let F := FinitePlacePadicCompletion v
  let f := finitePlacePadicEmbedding v
  let Tᵥ := T.map f
  let Uᵥ := (mapLaurentPolynomialCoefficients f).mapMatrix U
  let Mᵥ := f.mapMatrix M
  let Yᵥ := finitePlaceLaurentUnit v Y
  let Y₀ : Matrix (Fin d) (Fin d) F⸨X⸩ := Yᵥ
  let φ := (ofPowerSeries ℤ F).mapMatrix (m := Fin d)
  let ψ := (laurentPolynomialToSeries (k := F)).toRingHom.mapMatrix (m := Fin d)
  let e := laurentSeriesMap f
  let E := e.mapMatrix (m := Fin d)
  have hTMap : e (algebraMap K[X] K⸨X⸩ T) = ofPowerSeries ℤ F (Tᵥ : F⟦X⟧) :=
    (laurentSeriesMap_polynomial f T).trans (Polynomial.algebraMap_hahnSeries_apply ℤ Tᵥ)
  have hEulerMap : E (Y.val.map laurentEuler) = Y₀.map laurentEuler :=
    Matrix.ext fun i j => laurentSeriesMap_euler f (Y.val i j)
  have hM : E ((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (HahnSeries.C : F →+* F⸨X⸩).mapMatrix Mᵥ :=
    Matrix.ext fun i j => laurentSeriesMap_C f (M i j)
  have hU : E (laurentPolynomialToSeries.toRingHom.mapMatrix U) = ψ Uᵥ := by
    apply Matrix.ext
    intro i j
    change e (laurentPolynomialToSeries (U i j)) =
      laurentPolynomialToSeries (mapLaurentPolynomialCoefficients f (U i j))
    ext n
    simp only [e, laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff,
      mapLaurentPolynomialCoefficients_apply]
  have hSmul (x : K⸨X⸩) (A : Matrix (Fin d) (Fin d) K⸨X⸩) :
      E (x • A) = e x • E A := Matrix.ext fun i j => e.map_mul x (A i j)
  have hEq : ofPowerSeries ℤ F (Tᵥ : F⟦X⟧) •
      (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : F →+* F⸨X⸩).mapMatrix Mᵥ) =
      ψ Uᵥ * Y₀ := by
    have h := congrArg E hY
    rw [hSmul, hTMap, E.map_add, E.map_mul, E.map_mul, hEulerMap, hM, hU] at h
    exact h
  have hTᵥ : Tᵥ.coeff 0 ≠ 0 := by
    change (T.map f).coeff 0 ≠ 0
    rw [Polynomial.coeff_map, map_ne_zero_iff f f.injective]
    exact hT₀
  have hSplitᵥ : Mᵥ.charpoly.Splits (RingHom.id F) := charpoly_map_splits f M hSplit
  have hRatᵥ (x : F) (hx : x ∈ Mᵥ.charpoly.roots) : ∃ q : ℚ, (q : F) = x := by
    obtain ⟨a, ha, rfl⟩ := exists_charpoly_root_of_mem_map f M hSplit hx
    obtain ⟨q, rfl⟩ := hRat a ha
    exact ⟨q, (map_ratCast f q).symm⟩
  obtain ⟨L, U', Z, hZ₀, hFactor, hZ, _⟩ :=
    exists_normalized_clearedLaurentEuler_equation_of_laurentNumerator Tᵥ Uᵥ Yᵥ Mᵥ hEq
  obtain ⟨G, hRadG, hRadZ, hEuler⟩ := exists_positive_radii_of_cleared_rational_eulerReduction
    (finitePlaceRationalPrime v) Tᵥ U' hTᵥ Z Mᵥ hZ₀ hZ hSplitᵥ hRatᵥ
  have hDet : PowerSeries.constantCoeff F Z.det ≠ 0 := by
    rw [RingHom.map_det, hZ₀, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨W, hZW, _, hRadW⟩ := TateDisk.exists_matrixInverse_radius_ge_of_euler G Z Mᵥ hDet hEuler
  let P : Matrix (Fin d) (Fin d) (LaurentPolynomial F) := L
  let Q : Matrix (Fin d) (Fin d) (LaurentPolynomial F) := ↑L⁻¹
  have hFactor' : Y₀ = ψ P * φ Z := hFactor
  have hInv : (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) F⸨X⸩) = φ W * ψ Q := by
    apply Yᵥ.isUnit.mul_left_cancel
    change Y₀ * (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) F⸨X⸩) = Y₀ * (φ W * ψ Q)
    rw [show Y₀ * (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) F⸨X⸩) = 1 from Yᵥ.mul_inv, hFactor']
    change 1 = (ψ P * φ Z) * (φ W * ψ Q)
    rw [mul_assoc, ← mul_assoc (φ Z) (φ W), ← map_mul, hZW, map_one, one_mul,
      ← map_mul, show P * Q = 1 from L.mul_inv, map_one]
  have hRadius : matrixLaurentRadius Y₀ = matrixPowerSeriesRadius Z := by
    rw [hFactor', matrixLaurentRadius_eq_of_finiteLaurentUnit_mul L, matrixLaurentRadius_ofPowerSeries]
  have hTr (A : Matrix (Fin d) (Fin d) F⸨X⸩) :
      matrixLaurentRadius Aᵀ = matrixLaurentRadius A := by
    simp only [matrixLaurentRadius, matrixPowerSeriesRadius, Matrix.transpose_apply, Matrix.map_apply]
    exact iInf_comm
  let V : (Matrix (Fin d) (Fin d) (LaurentPolynomial F))ˣ :=
    { val := Qᵀ
      inv := Pᵀ
      val_inv := by rw [← Matrix.transpose_mul, show P * Q = 1 from L.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, show Q * P = 1 from L.inv_mul, Matrix.transpose_one] }
  have hRight : matrixLaurentRadius (φ W * ψ Q) = matrixLaurentRadius (φ W) := by
    rw [← hTr (φ W * ψ Q), Matrix.transpose_mul]
    have hψ : (ψ Q)ᵀ = ψ (V : Matrix (Fin d) (Fin d) (LaurentPolynomial F)) := Matrix.ext fun i j => rfl
    change matrixLaurentRadius ((ψ Q)ᵀ * (φ W)ᵀ) = _
    rw [hψ, matrixLaurentRadius_eq_of_finiteLaurentUnit_mul V, hTr]
  have hInverseRadius : matrixLaurentRadius (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) F⸨X⸩) =
      matrixPowerSeriesRadius W := by
    rw [hInv, hRight, matrixLaurentRadius_ofPowerSeries]
  change 0 < (min 1 (min (matrixLaurentRadius Y₀)
    (matrixLaurentRadius (↑Yᵥ⁻¹ : Matrix (Fin d) (Fin d) F⸨X⸩)))).toReal
  rw [hRadius, hInverseRadius]
  have hPos : 0 < min 1 (min (matrixPowerSeriesRadius Z) (matrixPowerSeriesRadius W)) :=
    lt_min zero_lt_one (lt_min hRadZ ((lt_min hRadG hRadZ).trans_le hRadW))
  have hFin : min 1 (min (matrixPowerSeriesRadius Z) (matrixPowerSeriesRadius W)) ≠ ⊤ :=
    ((min_le_left (1 : ℝ≥0∞) _).trans_lt ENNReal.one_lt_top).ne
  exact ENNReal.toReal_pos hPos.ne' hFin

/-- Positivity for the special case of a polynomial Euler numerator. -/
theorem finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler
    (v : FinitePlace K) (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (hT₀ : T.coeff 0 ≠ 0) (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ)
    (M : Matrix (Fin d) (Fin d) K)
    (hY : let Y₀ : Matrix (Fin d) (Fin d) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a) :
    0 < numberFieldLaurentOrdinaryRadius Y v := by
  have hU : laurentPolynomialToSeries.toRingHom.mapMatrix (Polynomial.toLaurent.mapMatrix U) =
      (algebraMap K[X] K⸨X⸩).mapMatrix U :=
    Matrix.ext fun i j =>
      RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) (U i j)
  exact finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler_of_laurentNumerator
    v T (Polynomial.toLaurent.mapMatrix U) hT₀ Y M (by rwa [hU]) hSplit hRat

end EValuesFactorization
