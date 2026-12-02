import EValuesFactorization.AnalyticEulerGaugeDescent
import EValuesFactorization.ChristolRotation
import EValuesFactorization.RotationInvariantGauge

/-! Analytic Frobenius descent above the factorial radius for small split residues. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))] {r : ℕ}

set_option maxHeartbeats 1500000 in
/-- Above the factorial radius and with split small residue, the connection
has an analytic normalized gauge and an analytic Frobenius descendant. -/
theorem exists_analyticChristolConnection_with_covariance
    {ρ : ℝ≥0} [Fact (0 < ρ)]
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    [Fact (0 < ρ ^ p)]
    (f : TateDisk K ρ →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K ρ))
    (hRadius : ∀ i j, (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor ρ).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    ∃ H : (Matrix (Fin r) (Fin r) (TateDisk K ρ))ˣ,
      (TateDisk.evalAtZero ρ).mapMatrix (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)) = 1 ∧
      (∀ hu : ‖ζ‖₊ = 1, (TateDisk.rotate hu).mapMatrix
        (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)) *
          christolRotationMatrix ζ (TateDisk.eulerFallingConnection G) = H) ∧
      let Z := (TateDisk.taylor ρ).mapMatrix (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)) * Y
      let Z' := Z.map (downsamplePowerSeries p)
      ∃ D' : Matrix (Fin r) (Fin r) (TateDisk K (ρ ^ p)),
        (TateDisk.taylor (ρ ^ p)).mapMatrix D' * Z' =
          (p : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
        (∀ i j, powerSeriesRadius (Z' i j) = powerSeriesRadius (Z i j) ^ p) ∧
        (min ((ρ : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius Z') =
          (min (ρ : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p) ∧
        (TateDisk.expand K ρ p (Fact.out : p.Prime).pos).mapMatrix D' *
            (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)) =
          (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)).map TateDisk.euler +
            (H : Matrix (Fin r) (Fin r) (TateDisk K ρ)) * G := by
  have hp : p.Prime := Fact.out
  have hζNorm : ‖ζ‖₊ = 1 := by
    apply NNReal.eq
    change ‖ζ‖ = 1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne_zero).mp (by
      rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow])
  let B := christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)
  have hYUnit : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hY₀, Matrix.det_one]; exact isUnit_one))
  have hBY : (TateDisk.taylor ρ).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y :=
    taylor_christolRotationMatrix_mul_of_radius_gt_factorialRadius p f hf G hRadius
      hζ Y M hSplit hRoots hY
  obtain ⟨H, hH, hZ, hCov⟩ := TateDisk.exists_normalized_analyticGauge_with_covariance hζ hp.pos hζNorm
    B Y hYUnit hY₀ hBY
  obtain ⟨D', hEquation, hEntryRadius, hPullback⟩ :=
    exists_analyticEulerGauge_descent_with_pullback hp.pos G H Y M hH hY₀ hY hZ
  refine ⟨H, hH, (fun _ => hCov), D', hEquation, hEntryRadius, ?_, hPullback⟩
  exact truncate_matrixPowerSeriesRadius_downsample_eq_of_analyticGauge hp.pos H Y hZ

/-- Above the factorial radius and with split small residue, the connection
has an analytic descendant and the capped ordinary radius is raised to `p`. -/
theorem exists_analyticChristolConnection
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hRadius : ∀ i j, (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    letI : Fact (0 < (1 : ℝ≥0) ^ p) := ⟨by simp⟩
    ∃ H : (Matrix (Fin r) (Fin r) (TateDisk K 1))ˣ,
      (TateDisk.evalAtZero 1).mapMatrix (H : Matrix (Fin r) (Fin r) (TateDisk K 1)) = 1 ∧
      let Z := (TateDisk.taylor 1).mapMatrix (H : Matrix (Fin r) (Fin r) (TateDisk K 1)) * Y
      let Z' := Z.map (downsamplePowerSeries p)
      ∃ D' : Matrix (Fin r) (Fin r) (TateDisk K ((1 : ℝ≥0) ^ p)),
        (TateDisk.taylor ((1 : ℝ≥0) ^ p)).mapMatrix D' * Z' =
          (p : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
        (∀ i j, powerSeriesRadius (Z' i j) = powerSeriesRadius (Z i j) ^ p) ∧
        min (1 : ℝ≥0∞) (matrixPowerSeriesRadius Z') =
          (min (1 : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p := by
  letI : Fact (0 < (1 : ℝ≥0) ^ p) := ⟨by simp⟩
  obtain ⟨H, hH, _, D', hEquation, hEntryRadius, hRadiusOrdinary, _⟩ :=
    exists_analyticChristolConnection_with_covariance p f hf G hRadius hζ Y M hSplit hRoots hY hY₀
  exact ⟨H, hH, D', hEquation, hEntryRadius, by simpa only [ENNReal.coe_one, one_pow] using hRadiusOrdinary⟩

end EValuesFactorization
