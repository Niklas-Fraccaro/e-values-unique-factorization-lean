import EValuesFactorization.ChristolGaussFrobenius
import EValuesFactorization.LocalEulerGaugeRadius

/-! Generic radius invariance for analytic Euler gauges at a Gauss point. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

/-- An analytic Euler transport preserves the capped Gauss-point radius
when its local inverse has the same radius bound. -/
theorem capped_gaussEulerRadius_eq_of_analytic_transport {t : E} (ht : IsGaussPoint (K := K) r t)
    (A B P : Matrix (Fin d) (Fin d) (TateDisk K r))
    (hP : P.map euler + P * A = B * P)
    (U : (Matrix (Fin d) (Fin d) E⟦X⟧)ˣ)
    (hU : (U : Matrix (Fin d) (Fin d) E⟦X⟧) =
      ((taylor r).comp (translateToGaussPoint ht)).mapMatrix P)
    (hUi : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (↑U⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧)) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht B)) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht A)) := by
  let T := (taylor (K := E) r)
  let σ := translateToGaussPoint ht
  let τ := T.comp σ
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    rw [h, nnnorm_zero] at hn
    exact (Fact.out : 0 < r).ne' hn.symm
  have hBound : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (U : Matrix (Fin d) (Fin d) E⟦X⟧) := by
    rw [hU]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix (σ.mapMatrix P)
  have hD : τ.mapMatrix (P.map euler) =
      (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative (τ.mapMatrix P) := by
    ext i j : 1
    change τ (euler (P i j)) = _
    exact taylor_translateToGaussPoint_euler ht (P i j)
  have h := congrArg τ.mapMatrix hP
  change τ.mapMatrix (P.map euler + P * A) = τ.mapMatrix (B * P) at h
  rw [map_add, map_mul, map_mul, hD, ← hU] at h
  exact capped_localEulerRadius_eq_of_gauge ht₀ (r : ℝ≥0∞) (τ.mapMatrix A) (τ.mapMatrix B)
    U hBound hUi h

/-- A global unit gauge automatically has the local inverse radius bound. -/
theorem capped_gaussEulerRadius_eq_of_analytic_gauge {t : E} (ht : IsGaussPoint (K := K) r t)
    (A B : Matrix (Fin d) (Fin d) (TateDisk K r))
    (P : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (hP : (P : Matrix (Fin d) (Fin d) (TateDisk K r)).map euler +
      (P : Matrix (Fin d) (Fin d) (TateDisk K r)) * A = B * (P : Matrix (Fin d) (Fin d) (TateDisk K r))) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht B)) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht A)) := by
  let σ := translateToGaussPoint ht
  let τ := (taylor (K := E) r).comp σ
  let U := Units.map τ.mapMatrix.toMonoidHom P
  apply capped_gaussEulerRadius_eq_of_analytic_transport ht A B
    (P : Matrix (Fin d) (Fin d) (TateDisk K r)) hP U rfl
  exact le_matrixPowerSeriesRadius_taylorMapMatrix (σ.mapMatrix (↑P⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r)))

end EValuesFactorization.TateDisk
