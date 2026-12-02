import EValuesFactorization.MeromorphicTateGaugeRadius
import EValuesFactorization.VisibleTateCompanionFundamental

/-! Visible slopes of normalized fundamental matrices on the centered unit disk. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- The capped radius of a meromorphic system at the canonical Gauss point. -/
def unitDiskMeromorphicMatrixCappedRadius (A : Matrix (Fin d) (Fin d) (Meromorphic K 1))
    (x : ℝ) : ℝ≥0∞ :=
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  meromorphicGaussCappedRadius (unitDiskGaussRadius_le_one x) (CompletedGaussField.isGaussPoint hr) A

/-- The capped radius of the actual normalized Taylor solution of an analytic
matrix system on the unit disk. -/
def unitDiskAnalyticMatrixCappedRadius (A : Matrix (Fin d) (Fin d) (TateDisk K 1))
    (x : ℝ) : ℝ≥0∞ :=
  let E := CompletedGaussField K (unitDiskGaussRadius_pos x)
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  min (unitDiskGaussRadius x : ℝ≥0∞) (matrixPowerSeriesRadius
    (formalFundamentalMatrix ((unitDiskTaylorAtGauss x).mapMatrix A)))

omit [CharZero K] in
theorem unitDiskAnalyticMatrixCappedRadius_eq_meromorphic
    (A : Matrix (Fin d) (Fin d) (TateDisk K 1)) (x : ℝ) :
    unitDiskAnalyticMatrixCappedRadius A x =
      unitDiskMeromorphicMatrixCappedRadius ((algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix A) x := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let φ : Meromorphic K 1 →+* E⟦X⟧ := meromorphicTaylorAtGauss (unitDiskGaussRadius_le_one x) ht
  have h : φ.mapMatrix ((algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix A) =
      (unitDiskTaylorAtGauss x).mapMatrix A := by
    apply Matrix.ext
    intro i j
    change φ (algebraMap (TateDisk K 1) (Meromorphic K 1) (A i j)) = unitDiskTaylorAtGauss x (A i j)
    exact meromorphicTaylorAtGauss_algebraMap (unitDiskGaussRadius_le_one x) ht (A i j)
  change min (r : ℝ≥0∞) (matrixPowerSeriesRadius (formalFundamentalMatrix ((unitDiskTaylorAtGauss x).mapMatrix A))) =
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      (formalFundamentalMatrix (φ.mapMatrix ((algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix A))))
  rw [h]

theorem unitDiskMeromorphicMatrixCappedRadius_eq_of_gauge
    (A B : Matrix (Fin d) (Fin d) (Meromorphic K 1)) (P : (Matrix (Fin d) (Fin d) (Meromorphic K 1))ˣ)
    (hGauge : matrixDerivative meromorphicDerivation (↑P) + (↑P : Matrix _ _ _) * A =
      B * (↑P : Matrix _ _ _)) (x : ℝ) :
    unitDiskMeromorphicMatrixCappedRadius A x = unitDiskMeromorphicMatrixCappedRadius B x := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  exact meromorphicGaussCappedRadius_eq_of_gauge (unitDiskGaussRadius_le_one x)
    (CompletedGaussField.isGaussPoint hr) A B P hGauge

theorem unitDiskMeromorphicMatrixCappedRadius_companion_eq
    (P Q : Fin (d + 1) → TateDisk K 1) (hQ : ∀ i, Q i ≠ 0) (x : ℝ) :
    let ι := algebraMap (TateDisk K 1) (Meromorphic K 1)
    unitDiskMeromorphicMatrixCappedRadius (differentialCompanionMatrix (fun i => ι (P i) / ι (Q i))) x =
      unitDiskTateCompanionCappedRadius P Q x := by
  let ι := algebraMap (TateDisk K 1) (Meromorphic K 1)
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let E := CompletedGaussField K hr
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ : Meromorphic K 1 →+* E⟦X⟧ := meromorphicTaylorAtGauss (unitDiskGaussRadius_le_one x) ht
  have h : φ.mapMatrix (differentialCompanionMatrix (fun i => ι (P i) / ι (Q i))) =
      unitDiskTateCompanionFormalMatrix P Q x := by
    rw [mapMatrix_differentialCompanionMatrix, unitDiskTateCompanionFormalMatrix]
    apply congrArg differentialCompanionMatrix
    funext i
    exact meromorphicTaylorAtGauss_div (unitDiskGaussRadius_le_one x) ht (P i) (Q i) (hQ i)
  change min (r : ℝ≥0∞) (matrixPowerSeriesRadius
    (formalFundamentalMatrix (φ.mapMatrix (differentialCompanionMatrix (fun i => ι (P i) / ι (Q i)))))) = _
  rw [h, unitDiskTateCompanionCappedRadius_eq_formalFundamentalMatrix P Q hQ x]

/-- One fixed companion equation computes the capped radii of the system at
every Gauss radius of the unit disk. -/
theorem exists_unitDiskTateCompanionSameRadius (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) :
    ∃ (P Q : Fin (d + 1) → TateDisk K 1), (∀ i, Q i ≠ 0) ∧
      ∀ x, unitDiskMeromorphicMatrixCappedRadius A x = unitDiskTateCompanionCappedRadius P Q x := by
  obtain ⟨c, G, hG⟩ := TateDisk.exists_meromorphicCompanionGauge A
  have hFrac (i : Fin (d + 1)) := IsFractionRing.div_surjective (A := TateDisk K 1) (c i)
  choose P Q hQ hc using hFrac
  have hc' : (fun i => algebraMap (TateDisk K 1) (Meromorphic K 1) (P i) /
      algebraMap (TateDisk K 1) (Meromorphic K 1) (Q i)) = c := funext hc
  refine ⟨P, Q, fun i => nonZeroDivisors.ne_zero (hQ i), fun x => ?_⟩
  calc
    _ = unitDiskMeromorphicMatrixCappedRadius (differentialCompanionMatrix c) x :=
      unitDiskMeromorphicMatrixCappedRadius_eq_of_gauge A _ G hG x
    _ = _ := by
      rw [← hc']
      exact unitDiskMeromorphicMatrixCappedRadius_companion_eq P Q
        (fun i => nonZeroDivisors.ne_zero (hQ i)) x

section Visible

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

/-- A log-affine interval strictly below the factorial threshold for a
meromorphic matrix system has rational slope of denominator at most its rank. -/
theorem visible_log_unitDiskMeromorphicMatrixCappedRadius_affine_slope
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) {a b slope intercept : ℝ}
    (hab : a < b) (hb : b < 0)
    (hVisible : ∀ x ∈ Set.Ioo a b, unitDiskMeromorphicMatrixCappedRadius A x <
      (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (unitDiskMeromorphicMatrixCappedRadius A x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q := by
  obtain ⟨P, Q, hQ, hRadius⟩ := exists_unitDiskTateCompanionSameRadius A
  exact visible_log_unitDiskTateCompanionCappedRadius_affine_slope p P Q hQ hab hb
    (fun x hx => hRadius x ▸ hVisible x hx) (fun x hx => hRadius x ▸ hAffine x hx)

/-- The visible rank-denominator bound applies to the actual normalized
fundamental matrix of every analytic system on the unit disk. -/
theorem visible_log_unitDiskAnalyticMatrixCappedRadius_affine_slope
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) {a b slope intercept : ℝ}
    (hab : a < b) (hb : b < 0)
    (hVisible : ∀ x ∈ Set.Ioo a b, unitDiskAnalyticMatrixCappedRadius A x <
      (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (unitDiskAnalyticMatrixCappedRadius A x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q :=
  visible_log_unitDiskMeromorphicMatrixCappedRadius_affine_slope p
    ((algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix A) hab hb
    (fun x hx => unitDiskAnalyticMatrixCappedRadius_eq_meromorphic A x ▸ hVisible x hx)
    (fun x hx => unitDiskAnalyticMatrixCappedRadius_eq_meromorphic A x ▸ hAffine x hx)

end Visible

end EValuesFactorization
