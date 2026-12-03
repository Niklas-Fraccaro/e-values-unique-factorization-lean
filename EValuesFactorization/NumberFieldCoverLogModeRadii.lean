import EValuesFactorization.LaurentMatrixRadiusNormalization
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.NumberFieldPadicCompletion

/-! The finite logarithmic factors preserve the common lower radius of the prefactor. -/

noncomputable section

open NumberField StrictEUnit
open scoped LaurentSeries Matrix Polynomial ENNReal

namespace EValuesFactorization

private theorem le_matrixLaurentRadius_mul_constant
    {L ι : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [Fintype ι] [DecidableEq ι]
    (Y : Matrix ι ι L⸨X⸩) (M : Matrix ι ι L) :
    matrixLaurentRadius Y ≤ matrixLaurentRadius (Y * (HahnSeries.C : L →+* L⸨X⸩).mapMatrix M) := by
  have hTranspose (Z : Matrix ι ι L⸨X⸩) : matrixLaurentRadius Zᵀ = matrixLaurentRadius Z := by
    simp only [matrixLaurentRadius, Matrix.transpose_apply]
    exact iInf_comm
  let C := (HahnSeries.C : L →+* L⸨X⸩).mapMatrix M
  change matrixLaurentRadius Y ≤ matrixLaurentRadius (Y * C)
  let U := Mᵀ.map fun c => (AddMonoidAlgebra.single (0 : ℤ) c : LaurentPolynomial L)
  have hU : laurentPolynomialToSeries.toRingHom.mapMatrix U = Cᵀ := by
    ext i j : 1
    change laurentPolynomialToSeries (AddMonoidAlgebra.single (0 : ℤ) (M j i)) =
      HahnSeries.C (M j i)
    rw [laurentPolynomialToSeries_single, HahnSeries.C_apply]
  rw [← hTranspose Y, ← hTranspose (Y * C), Matrix.transpose_mul, ← hU]
  exact le_matrixLaurentRadius_mul_finiteLaurentMatrix U Yᵀ

/-- Every coefficient of the logarithm has at least the radius of the
common Laurent prefactor when its factor is a constant matrix. -/
theorem le_numberFieldCoverLogModeRadii
    {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (v : FinitePlace K) (Y : Matrix ι ι K⸨X⸩) (P : Matrix ι ι (K⸨X⸩)[X])
    (M : ℕ → Matrix ι ι K)
    (h : ∀ k, P.map (fun u => u.coeff k) = Y * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k))
    (k : ℕ) :
    matrixLaurentRadius (Y.map (laurentSeriesMap (finitePlacePadicEmbedding v))) ≤
      matrixLaurentRadius (P.map fun u => laurentSeriesMap (finitePlacePadicEmbedding v) (u.coeff k)) := by
  let f := finitePlacePadicEmbedding v
  let φ := laurentSeriesMap f
  let C := (HahnSeries.C : FinitePlacePadicCompletion v →+* (FinitePlacePadicCompletion v)⸨X⸩)
  have hC : (((HahnSeries.C : K →+* K⸨X⸩).mapMatrix (M k)).map φ) = C.mapMatrix ((M k).map f) :=
    Matrix.ext fun i j => laurentSeriesMap_C f (M k i j)
  change matrixLaurentRadius (Y.map φ) ≤ matrixLaurentRadius ((P.map fun u => u.coeff k).map φ)
  rw [h k, Matrix.map_mul, hC]
  exact le_matrixLaurentRadius_mul_constant (Y.map φ) ((M k).map f)

end EValuesFactorization
