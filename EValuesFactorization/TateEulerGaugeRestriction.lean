import EValuesFactorization.ChristolRestriction
import EValuesFactorization.TateEulerGaugeRadius

/-! Analytic Euler transports and unit gauges on smaller concentric Tate disks. -/

noncomputable section

open scoped NNReal ENNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s r : ℝ≥0} [Fact (0 < s)] [Fact (0 < r)] {d : ℕ}

/-- Restriction carries an analytic Euler transport to the same transport on
the smaller disk. -/
theorem restrict_euler_transport (hs : s ≤ r)
    (A B P : Matrix (Fin d) (Fin d) (TateDisk K r))
    (hP : P.map euler + P * A = B * P) :
    let σ := restrict (K := K) hs
    (σ.mapMatrix P).map euler + σ.mapMatrix P * σ.mapMatrix A =
      σ.mapMatrix B * σ.mapMatrix P := by
  let σ := restrict (K := K) hs
  have hE : σ.mapMatrix (P.map euler) = (σ.mapMatrix P).map euler :=
    Matrix.ext fun i j => restrict_euler hs (P i j)
  simpa only [map_add, map_mul, hE] using congrArg σ.mapMatrix hP

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [CharZero E]

set_option maxHeartbeats 900000 in
/-- A fixed unit Euler gauge gives capped Gauss-radius equality on every
smaller concentric disk. -/
theorem capped_gaussEulerRadius_eq_of_analytic_gauge_restrict
    (hs : s ≤ r) {t : E} (ht : IsGaussPoint (K := K) s t)
    (A B : Matrix (Fin d) (Fin d) (TateDisk K r))
    (P : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (hP : (P : Matrix (Fin d) (Fin d) (TateDisk K r)).map euler +
      (P : Matrix (Fin d) (Fin d) (TateDisk K r)) * A =
        B * (P : Matrix (Fin d) (Fin d) (TateDisk K r))) :
    let σ := restrict (K := K) hs
    min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix B))) =
      min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix A))) := by
  let σ := restrict (K := K) hs
  let P' := Units.map σ.mapMatrix.toMonoidHom P
  apply capped_gaussEulerRadius_eq_of_analytic_gauge ht (σ.mapMatrix A) (σ.mapMatrix B) P'
  exact restrict_euler_transport hs A B _ hP

end EValuesFactorization.TateDisk
