import EValuesFactorization.VisibleMeromorphicTateRadius
import EValuesFactorization.LocalEulerFundamentalMatrix

/-! Visible slopes for analytic Euler systems via meromorphic ordinary differentiation. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

namespace TateDisk

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {d : ℕ}

omit [CompleteSpace K] in
theorem restrictedTaylorAtGauss_X (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) :
    restrictedTaylorAtGauss hsr ht (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r) =
      PowerSeries.C E t + PowerSeries.X := by
  change taylor s (translateToGaussPoint ht
    (restrict hsr (↑(show GaussPolynomial K r from Polynomial.X) : TateDisk K r))) = _
  rw [restrict_coe, taylor_translateToGaussPoint_coe]
  change ((Polynomial.taylor t (Polynomial.map (algebraMap K E) (Polynomial.X : Polynomial K)) :
      Polynomial E) : E⟦X⟧) = _
  rw [Polynomial.map_X, Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

/-- Dividing the Euler coefficient by the centered coordinate gives the
ordinary derivative system over the meromorphic function field. -/
def analyticEulerOrdinaryMatrix (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    Matrix (Fin d) (Fin d) (Meromorphic K r) :=
  G.map fun f => algebraMap (TateDisk K r) (Meromorphic K r) f / meromorphicX

theorem mapMatrix_analyticEulerOrdinaryMatrix (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    (meromorphicTaylorAtGauss hsr ht).mapMatrix (analyticEulerOrdinaryMatrix G) =
      (PowerSeries.C E t + PowerSeries.X)⁻¹ • (restrictedTaylorAtGauss hsr ht).mapMatrix G := by
  let X₀ : TateDisk K r := ↑(show GaussPolynomial K r from Polynomial.X)
  let τ : TateDisk K r →+* E⟦X⟧ := restrictedTaylorAtGauss hsr ht
  let φ : Meromorphic K r →+* E⟦X⟧ := meromorphicTaylorAtGauss hsr ht
  let x : E⟦X⟧ := PowerSeries.C E t + PowerSeries.X
  have hX : τ X₀ = x := restrictedTaylorAtGauss_X hsr ht
  have hX₀ : X₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hX
    have h₁ := congrArg (PowerSeries.coeff E 1) hX
    simp [x, PowerSeries.coeff_C, PowerSeries.coeff_X] at h₁
  apply Matrix.ext
  intro i j
  let ι := algebraMap (TateDisk K r) (Meromorphic K r)
  change φ (ι (G i j) / ι X₀) = x⁻¹ * τ (G i j)
  have h := meromorphicTaylorAtGauss_div hsr ht (G i j) X₀ hX₀
  change φ (ι (G i j) / ι X₀) = τ (G i j) * (τ X₀)⁻¹ at h
  rw [h, hX, mul_comm]

/-- At any Gauss point, the meromorphic ordinary system and the analytic Euler
system have the same normalized solution and capped radius. -/
theorem meromorphicGaussCappedRadius_analyticEulerOrdinaryMatrix [CharZero E]
    (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    meromorphicGaussCappedRadius hsr ht (analyticEulerOrdinaryMatrix G) =
      min (s : ℝ≥0∞) (matrixPowerSeriesRadius
        (localEulerFundamentalMatrix t ((restrictedTaylorAtGauss hsr ht).mapMatrix G))) := by
  rw [meromorphicGaussCappedRadius, mapMatrix_analyticEulerOrdinaryMatrix, localEulerFundamentalMatrix]

end TateDisk

open TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- The capped normalized Gauss radius of an analytic Euler matrix on the unit disk. -/
def unitDiskAnalyticEulerCappedRadius (G : Matrix (Fin d) (Fin d) (TateDisk K 1)) (x : ℝ) : ℝ≥0∞ :=
  let hr := unitDiskGaussRadius_pos x
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  min (unitDiskGaussRadius x : ℝ≥0∞) (matrixPowerSeriesRadius
    (localEulerFundamentalMatrix (CompletedGaussField.point (K := K) hr) ((unitDiskTaylorAtGauss x).mapMatrix G)))

theorem unitDiskAnalyticEulerCappedRadius_eq_meromorphic
    (G : Matrix (Fin d) (Fin d) (TateDisk K 1)) (x : ℝ) :
    unitDiskAnalyticEulerCappedRadius G x =
      unitDiskMeromorphicMatrixCappedRadius (analyticEulerOrdinaryMatrix G) x := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  exact (meromorphicGaussCappedRadius_analyticEulerOrdinaryMatrix (unitDiskGaussRadius_le_one x)
    (CompletedGaussField.isGaussPoint hr) G).symm

/-- The visible rank-denominator bound applies to the actual normalized
fundamental matrix of every analytic Euler system on the unit disk. -/
theorem visible_log_unitDiskAnalyticEulerCappedRadius_affine_slope
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) {a b slope intercept : ℝ}
    (hab : a < b) (hb : b < 0)
    (hVisible : ∀ x ∈ Set.Ioo a b, unitDiskAnalyticEulerCappedRadius G x <
      (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (unitDiskAnalyticEulerCappedRadius G x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q :=
  visible_log_unitDiskMeromorphicMatrixCappedRadius_affine_slope p (analyticEulerOrdinaryMatrix G) hab hb
    (fun x hx => unitDiskAnalyticEulerCappedRadius_eq_meromorphic G x ▸ hVisible x hx)
    (fun x hx => unitDiskAnalyticEulerCappedRadius_eq_meromorphic G x ▸ hAffine x hx)

end EValuesFactorization
