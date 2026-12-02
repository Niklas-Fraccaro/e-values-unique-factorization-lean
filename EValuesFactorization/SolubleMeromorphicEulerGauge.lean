import EValuesFactorization.AnalyticEulerNormReduction
import EValuesFactorization.AnalyticEulerReductionNormalization
import EValuesFactorization.CompanionGaussBound

/-! A soluble Euler system has an actual meromorphic transport to a bounded companion. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

set_option maxHeartbeats 2300000 in
/-- An analytic Euler system admits a meromorphic gauge from an Euler
companion matrix with a rank-dependent unit Gauss bound. -/
theorem exists_Euler_meromorphicGauge_rankBound
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1)) :
    let r := unitDiskGaussRadius 0
    let hr := unitDiskGaussRadius_pos 0
    letI : Fact (0 < r) := ⟨hr⟩
    let e := evalMeromorphicAtGauss (unitDiskGaussRadius_le_one 0)
      (CompletedGaussField.isGaussPoint (K := K) hr)
    let R := unitDiskAnalyticEulerCappedRadius G 0
    let b := max 1 ((padicFactorialRadius p / R.toNNReal) ^ (d + 1))
    ∃ (B : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1))
      (H : (Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1))ˣ),
      (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)).map meromorphicEuler +
        (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) * B =
          (algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix G *
            (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) ∧
      0 < R ∧ ∀ i j, ‖e (B i j)‖ ≤ (b : ℝ) := by
  let F := Meromorphic K 1
  let r := unitDiskGaussRadius 0
  let hr := unitDiskGaussRadius_pos 0
  letI : Fact (0 < r) := ⟨hr⟩
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let e := evalMeromorphicAtGauss (unitDiskGaussRadius_le_one 0) ht
  let R := unitDiskAnalyticEulerCappedRadius G 0
  let b := max 1 ((padicFactorialRadius p / R.toNNReal) ^ (d + 1))
  let ι := algebraMap (TateDisk K 1) F
  let x : F := meromorphicX
  let δ : Derivation K F F := meromorphicDerivation
  let A := analyticEulerOrdinaryMatrix G
  obtain ⟨c, P, hP⟩ := TateDisk.exists_meromorphicCompanionGauge A
  let C := differentialCompanionMatrix c
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) F := ↑P⁻¹
  let H := P⁻¹
  let B := x • C
  have hFrac (i : Fin (d + 1)) := IsFractionRing.div_surjective (A := TateDisk K 1) (c i)
  choose PN Q hQ hc using hFrac
  have hFracEq : (fun i => ι (PN i) / ι (Q i)) = c := funext hc
  have hComp : unitDiskTateCompanionCappedRadius PN Q 0 = R := by
    change unitDiskTateCompanionCappedRadius PN Q 0 = unitDiskAnalyticEulerCappedRadius G 0
    rw [← unitDiskMeromorphicMatrixCappedRadius_companion_eq PN Q
      (fun i => nonZeroDivisors.ne_zero (hQ i)), hFracEq,
      ← unitDiskMeromorphicMatrixCappedRadius_eq_of_gauge A C P hP,
      ← unitDiskAnalyticEulerCappedRadius_eq_meromorphic G]
  obtain ⟨hPos, hBound⟩ := unitDiskTateCompanionGaussBound p PN Q
  rw [hComp] at hPos hBound
  have hEval (a : TateDisk K 1) : e (ι a) = unitDiskEvalAtGauss 0 a := by
    change PowerSeries.constantCoeff _ (meromorphicTaylorAtGauss _ ht (ι a)) = _
    rw [meromorphicTaylorAtGauss_algebraMap]
    rfl
  have hCoeff (i : Fin (d + 1)) : ‖e (c i)‖ ≤ (b : ℝ) := by
    rw [← hc i, map_div₀, hEval, hEval]
    change ‖unitDiskGaussFraction 0 (PN i) (Q i)‖ ≤ (b : ℝ)
    exact_mod_cast hBound i
  have hxNorm : ‖e x‖ = 1 := by
    rw [show e x = CompletedGaussField.point (K := K) hr from evalMeromorphicAtGauss_X _ ht]
    have hOne : unitDiskGaussRadius 0 = (1 : ℝ≥0) := by simp [unitDiskGaussRadius]
    exact congrArg NNReal.toReal (ht.nnnorm_eq.trans hOne)
  have hb : (1 : ℝ) ≤ b := by
    have h : (1 : ℝ≥0) ≤ b := le_max_left _ _
    exact_mod_cast h
  have hNorm (i j : Fin (d + 1)) : ‖e (B i j)‖ ≤ (b : ℝ) := by
    change ‖e (x * C i j)‖ ≤ (b : ℝ)
    rw [map_mul, _root_.norm_mul, hxNorm, one_mul]
    cases i using Fin.lastCases with
    | last => simpa [C, differentialCompanionMatrix] using hCoeff j
    | cast i =>
        by_cases hij : i.succ = j <;>
          simp [C, differentialCompanionMatrix, hij, hb, zero_le_one.trans hb]
  have hV : matrixDerivative δ V + V * C = A * V :=
    matrixDerivative_inv_transport δ P A C hP
  have hx₀ : x ≠ 0 := by
    intro h
    have h' := meromorphicDerivation_X (K := K) (r := 1)
    change δ x = 1 at h'
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  have hXA : x • A = ι.mapMatrix G := by
    ext i j : 1
    change x * (ι (G i j) / x) = ι (G i j)
    rw [mul_comm x, div_mul_cancel₀ _ hx₀]
  refine ⟨B, H, ?_, hPos, hNorm⟩
  change x • matrixDerivative δ V + V * (x • C) = ι.mapMatrix G * V
  rw [Matrix.mul_smul, ← smul_add, hV, ← Matrix.smul_mul, hXA]

/-- The rank-dependent bound specializes to one for a soluble system. -/
theorem exists_solubleEuler_meromorphicGauge_bounded
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) (TateDisk K 1))
    (hSoluble : unitDiskAnalyticEulerCappedRadius G 0 = 1) :
    let r := unitDiskGaussRadius 0
    let hr := unitDiskGaussRadius_pos 0
    letI : Fact (0 < r) := ⟨hr⟩
    let e := evalMeromorphicAtGauss (unitDiskGaussRadius_le_one 0)
      (CompletedGaussField.isGaussPoint (K := K) hr)
    ∃ (B : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1))
      (H : (Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1))ˣ),
      (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)).map meromorphicEuler +
        (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) * B =
          (algebraMap (TateDisk K 1) (Meromorphic K 1)).mapMatrix G *
            (H : Matrix (Fin (d + 1)) (Fin (d + 1)) (Meromorphic K 1)) ∧
      ∀ i j, ‖e (B i j)‖ ≤ 1 := by
  obtain ⟨B, H, hGauge, _, hBound⟩ := exists_Euler_meromorphicGauge_rankBound p G
  have hω : padicFactorialRadius p ^ (d + 1) ≤ 1 :=
    pow_le_one₀ (zero_le _) (padicFactorialRadius_lt_one p).le
  refine ⟨B, H, hGauge, fun i j => ?_⟩
  simpa only [hSoluble, ENNReal.toNNReal_one, div_one, max_eq_left hω, NNReal.coe_one] using hBound i j

end EValuesFactorization
