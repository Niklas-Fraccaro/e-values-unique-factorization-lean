import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! Preservation of the capped Laurent radius by the inverse at good places. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- At a place where the cleared denominator has unit constant and integral
coefficients, taking the inverse preserves the common capped radius. -/
theorem finitePlace_capped_laurentRadii_eq_of_cleared_euler_of_laurentNumerator
    (v : FinitePlace K) (T : K[X]) (U : Matrix (Fin d) (Fin d) (LaurentPolynomial K))
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (M : Matrix (Fin d) (Fin d) K)
    (hY : algebraMap K[X] K⸨X⸩ T •
        (Y.val.map laurentEuler + Y.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      laurentPolynomialToSeries.toRingHom.mapMatrix U * Y.val)
    (hUnit : ‖(finitePlacePolynomial v T).coeff 0‖₊ = 1)
    (hIntegral : ∀ n, ‖(finitePlacePolynomial v T).coeff n‖₊ ≤ 1) :
    min 1 (min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
      (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) =
    min 1 (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val) := by
  let L := FinitePlacePadicCompletion v
  let f := finitePlacePadicEmbedding v
  let T' := finitePlacePolynomial v T
  let U' := (mapLaurentPolynomialCoefficients f).mapMatrix U
  let Y' := finitePlaceLaurentUnit v Y
  let M' := f.mapMatrix M
  let e := laurentSeriesMap f
  let E := e.mapMatrix (m := Fin d)
  have hSmul (x : K⸨X⸩) (A : Matrix (Fin d) (Fin d) K⸨X⸩) :
      E (x • A) = e x • E A := Matrix.ext fun i j => e.map_mul x (A i j)
  have hT : e (algebraMap K[X] K⸨X⸩ T) = algebraMap L[X] L⸨X⸩ T' :=
    laurentSeriesMap_polynomial f T
  have hEuler : E (Y.val.map laurentEuler) = Y'.val.map laurentEuler :=
    Matrix.ext fun i j => laurentSeriesMap_euler f (Y.val i j)
  have hM : E ((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (HahnSeries.C : L →+* L⸨X⸩).mapMatrix M' :=
    Matrix.ext fun i j => laurentSeriesMap_C f (M i j)
  have hU : E (laurentPolynomialToSeries.toRingHom.mapMatrix U) =
      laurentPolynomialToSeries.toRingHom.mapMatrix U' := by
    apply Matrix.ext
    intro i j
    change e (laurentPolynomialToSeries (U i j)) =
      laurentPolynomialToSeries (mapLaurentPolynomialCoefficients f (U i j))
    ext n
    simp only [e, laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff,
      mapLaurentPolynomialCoefficients_apply]
  have hEq : algebraMap L[X] L⸨X⸩ T' •
      (Y'.val.map laurentEuler + Y'.val * (HahnSeries.C : L →+* L⸨X⸩).mapMatrix M') =
      laurentPolynomialToSeries.toRingHom.mapMatrix U' * Y'.val := by
    have h := congrArg E hY
    rw [hSmul, hT, E.map_add, E.map_mul, E.map_mul, hEuler, hM, hU] at h
    exact h
  have hInverse := min_one_matrixLaurentRadius_le_inverse_of_good_cleared_euler_of_laurentNumerator
    T' U' hUnit hIntegral Y' M' hEq
  change min 1 (min (matrixLaurentRadius Y'.val) (matrixLaurentRadius (Y'⁻¹).val)) =
    min 1 (matrixLaurentRadius Y'.val)
  rw [← min_assoc, min_eq_left hInverse]

/-- Outside a finite set of places, a cleared Laurent Euler frame and
its inverse have the same common radius as the frame capped at one. -/
theorem exists_finitePlace_capped_laurentRadii_eq_of_cleared_euler_of_laurentNumerator
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin d) (Fin d) (LaurentPolynomial K))
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (M : Matrix (Fin d) (Fin d) K)
    (hY : algebraMap K[X] K⸨X⸩ T •
        (Y.val.map laurentEuler + Y.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      laurentPolynomialToSeries.toRingHom.mapMatrix U * Y.val) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad,
      min 1 (min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) =
      min 1 (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val) := by
  obtain ⟨bad, hGood⟩ := exists_finitePlace_good_laurent_clearing T hT₀ M
  refine ⟨bad, fun v hv => ?_⟩
  obtain ⟨hUnit, hIntegral, _⟩ := hGood v hv
  exact finitePlace_capped_laurentRadii_eq_of_cleared_euler_of_laurentNumerator
    v T U Y M hY hUnit hIntegral

/-- The finite-place comparison for polynomial Euler numerators. -/
theorem exists_finitePlace_capped_laurentRadii_eq_of_cleared_euler
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (Y : (Matrix (Fin d) (Fin d) K⸨X⸩)ˣ) (M : Matrix (Fin d) (Fin d) K)
    (hY : algebraMap K[X] K⸨X⸩ T •
        (Y.val.map laurentEuler + Y.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (algebraMap K[X] K⸨X⸩).mapMatrix U * Y.val) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad,
      min 1 (min (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val)
        (matrixLaurentRadius ((finitePlaceLaurentUnit v Y)⁻¹).val)) =
      min 1 (matrixLaurentRadius (finitePlaceLaurentUnit v Y).val) := by
  have hU : laurentPolynomialToSeries.toRingHom.mapMatrix (Polynomial.toLaurent.mapMatrix U) =
      (algebraMap K[X] K⸨X⸩).mapMatrix U :=
    Matrix.ext fun i j =>
      RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) (U i j)
  exact exists_finitePlace_capped_laurentRadii_eq_of_cleared_euler_of_laurentNumerator
    T hT₀ (Polynomial.toLaurent.mapMatrix U) Y M (by rwa [hU])

end EValuesFactorization
