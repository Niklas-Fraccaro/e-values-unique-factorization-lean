import EValuesFactorization.LaurentMatrixRadiusNormalization
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.ChristolFallingCoefficients

/-! Inverting and transporting the normalized Laurent reduction. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries PowerSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Inversion and transposition give an Euler reduction of the dual system. -/
theorem transposedInverse_powerSeriesEuler (G Y W : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hYW : Y * W = 1) (hWY : W * Y = 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M) :
    (Wᵀ).map powerSeriesEuler = (-Gᵀ) * Wᵀ - Wᵀ * (PowerSeries.C K).mapMatrix (-Mᵀ) := by
  let C := (PowerSeries.C K).mapMatrix (m := ι)
  have hZero : (1 : Matrix ι ι K⟦X⟧).map powerSeriesEuler = 0 := by
    ext i j : 1
    change powerSeriesEuler ((1 : Matrix ι ι K⟦X⟧) i j) = 0
    by_cases h : i = j <;> simp [Matrix.one_apply, h, powerSeriesEuler]
  have h := powerSeriesEuler_matrix_mul Y W
  rw [hYW, hZero, hY, sub_mul, mul_assoc G, hYW, mul_one, mul_assoc Y] at h
  change 0 = G - Y * (C M * W) + Y * W.map powerSeriesEuler at h
  have hh := congrArg (fun Q : Matrix ι ι K⟦X⟧ => W * Q) h
  change W * 0 = W * (G - Y * (C M * W) + Y * W.map powerSeriesEuler) at hh
  rw [mul_zero, mul_add, mul_sub, ← mul_assoc W Y, ← mul_assoc W Y, hWY, one_mul, one_mul] at hh
  have hDer : W.map powerSeriesEuler = C M * W - W * G := by
    apply add_left_cancel (a := W * G - C M * W)
    rw [← hh]
    abel
  have hT := congrArg Matrix.transpose hDer
  change (Wᵀ).map powerSeriesEuler = (C M * W - W * G)ᵀ at hT
  have hC : (C M)ᵀ = C Mᵀ := Matrix.ext fun i j => rfl
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hC] at hT
  rw [hT, show (PowerSeries.C K).mapMatrix (-Mᵀ) = C (-Mᵀ) from rfl, map_neg, Matrix.mul_neg,
    Matrix.neg_mul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- The finite Laurent normalization identifies the ordinary radius after
any coefficient embedding into an ultrametric field. -/
theorem matrixPowerSeriesRadius_eq_of_mapped_finiteLaurentFactor
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] (f : K →+* L)
    (Y : Matrix ι ι K⸨X⸩) (Z : Matrix ι ι K⟦X⟧) (P : (Matrix ι ι (LaurentPolynomial K))ˣ)
    (h : Y = laurentPolynomialToSeries.toRingHom.mapMatrix (P : Matrix ι ι (LaurentPolynomial K)) *
      (ofPowerSeries ℤ K).mapMatrix Z) :
    matrixLaurentRadius ((laurentSeriesMap f).mapMatrix Y) =
      matrixPowerSeriesRadius ((PowerSeries.map f).mapMatrix Z) := by
  let Ψ := (laurentSeriesMap f).mapMatrix (m := ι)
  let P' := Units.map (mapLaurentPolynomialCoefficients f).mapMatrix.toMonoidHom P
  let Z' := (PowerSeries.map f).mapMatrix Z
  have hP : Ψ (laurentPolynomialToSeries.toRingHom.mapMatrix (P : Matrix ι ι (LaurentPolynomial K))) =
      laurentPolynomialToSeries.toRingHom.mapMatrix (P' : Matrix ι ι (LaurentPolynomial L)) := by
    ext i j : 1
    apply HahnSeries.ext
    funext n
    change (laurentSeriesMap f (laurentPolynomialToSeries (P.val i j))).coeff n =
      (laurentPolynomialToSeries (mapLaurentPolynomialCoefficients f (P.val i j))).coeff n
    simp only [laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff, mapLaurentPolynomialCoefficients_apply]
  have hZ : Ψ ((ofPowerSeries ℤ K).mapMatrix Z) = (ofPowerSeries ℤ L).mapMatrix Z' :=
    Matrix.ext fun i j => laurentSeriesMap_ofPowerSeries f (Z i j)
  change matrixLaurentRadius (Ψ Y) = matrixPowerSeriesRadius Z'
  rw [h, map_mul, hP, hZ, matrixLaurentRadius_eq_of_finiteLaurentUnit_mul P', matrixLaurentRadius_ofPowerSeries]

end EValuesFactorization
