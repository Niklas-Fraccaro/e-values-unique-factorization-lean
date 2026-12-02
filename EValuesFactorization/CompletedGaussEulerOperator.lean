import EValuesFactorization.CompletedGaussDerivative
import EValuesFactorization.FrobeniusGaussTranslation
import EValuesFactorization.TateEulerFallingConnection

/-! Euler differentiation at the completed generic point is contractive
and agrees with the Euler operation on the Tate disk. -/

noncomputable section

open StrictEUnit
open scoped NNReal Polynomial PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ≥0}

/-- The Euler derivation on the actual completed Gauss field. -/
def completedGaussEulerDerivation (hr : 0 < r) :
    Derivation K (CompletedGaussField K hr) (CompletedGaussField K hr) :=
  CompletedGaussField.point (K := K) hr • completedGaussDerivation (K := K) hr

theorem nnnorm_completedGaussEulerDerivation_le (hr : 0 < r) (x : CompletedGaussField K hr) :
    ‖completedGaussEulerDerivation hr x‖₊ ≤ ‖x‖₊ := by
  change ‖CompletedGaussField.point hr * completedGaussDerivative hr x‖₊ ≤ ‖x‖₊
  rw [nnnorm_mul, (CompletedGaussField.isGaussPoint (K := K) hr).nnnorm_eq]
  calc
    _ ≤ r * (r⁻¹ * ‖x‖₊) := mul_le_mul_left' (nnnorm_completedGaussDerivative_le hr x) r
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem norm_completedGaussEulerDerivation_le (hr : 0 < r) (x : CompletedGaussField K hr) :
    ‖completedGaussEulerDerivation hr x‖ ≤ ‖x‖ :=
  NNReal.coe_le_coe.mpr (nnnorm_completedGaussEulerDerivation_le hr x)

/-- Evaluation at the canonical Gauss point sends the disk coordinate to
the class of the rational-function coordinate. -/
theorem evalGaussPoint_completedGauss_coordinate (hr : 0 < r) [Fact (0 < r)] :
    TateDisk.evalGaussPoint (CompletedGaussField.isGaussPoint (K := K) hr)
      (TateDisk.coordinate r) = CompletedGaussField.point hr := by
  change PowerSeries.constantCoeff (CompletedGaussField K hr)
    (TateDisk.taylor r (TateDisk.translateToGaussPoint (CompletedGaussField.isGaussPoint hr)
      (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r))) = _
  rw [TateDisk.taylor_translateToGaussPoint_coe, constantCoeff_polynomialTaylorAt, Polynomial.eval₂_X]

/-- Tate Euler differentiation intertwines with the contractive scalar
derivation needed to construct the stable Gauss-field lattice. -/
theorem completedGaussEulerDerivation_evalGaussPoint [Fact (0 < r)] (f : TateDisk K r) :
    let hr : 0 < r := Fact.out
    let ev := TateDisk.evalGaussPoint (CompletedGaussField.isGaussPoint (K := K) hr)
    completedGaussEulerDerivation hr (ev f) = ev (TateDisk.euler f) := by
  let hr : 0 < r := Fact.out
  let ev := TateDisk.evalGaussPoint (CompletedGaussField.isGaussPoint (K := K) hr)
  change CompletedGaussField.point hr * completedGaussDerivative hr (ev f) =
    ev (TateDisk.coordinate r * TateDisk.derivative f)
  rw [map_mul, evalGaussPoint_completedGauss_coordinate, completedGaussDerivative_evalGaussPoint]

end EValuesFactorization
