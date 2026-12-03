import EValuesFactorization.TateEulerSystemBaseChange
import EValuesFactorization.PowerSeriesRadiusRescale

/-! Isometric base change and variable scaling for formal Euler reductions. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

variable {K L ι : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [Fintype ι] [DecidableEq ι]

/-- In an isometric field extension, the rescaling map preserves the
normalized Euler equation and weights each coefficient by a power of the
norm of the scaling parameter. -/
theorem map_rescale_formalEulerReduction (a : L) (G Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M) :
    let f := algebraMap K L
    let σ := (PowerSeries.rescale a).comp (PowerSeries.map f)
    let Y' := σ.mapMatrix Y
    let G' := σ.mapMatrix G
    let M' := f.mapMatrix M
    (PowerSeries.constantCoeff L).mapMatrix Y' = 1 ∧
      Y'.map powerSeriesEuler = G' * Y' - Y' * (PowerSeries.C L).mapMatrix M' ∧
      (∀ (H : Matrix ι ι K⟦X⟧) n i j,
        ‖PowerSeries.coeff L n ((σ.mapMatrix H) i j)‖ = ‖a‖ ^ n * ‖PowerSeries.coeff K n (H i j)‖) ∧
      (∀ H : Matrix ι ι K⟦X⟧, a ≠ 0 →
        matrixPowerSeriesRadius (σ.mapMatrix H) = matrixPowerSeriesRadius H / (‖a‖₊ : ℝ≥0∞)) := by
  let f := algebraMap K L
  let σ := (PowerSeries.rescale a).comp (PowerSeries.map f)
  let Y' := σ.mapMatrix Y
  have hCoeff (n : ℕ) (g : K⟦X⟧) :
      PowerSeries.coeff L n (σ g) = a ^ n * f (PowerSeries.coeff K n g) := by
    change PowerSeries.coeff L n (PowerSeries.rescale a (PowerSeries.map f g)) = _
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  have h₀ : (PowerSeries.constantCoeff L).mapMatrix Y' = 1 := by
    rw [← map_one f.mapMatrix, ← hY₀]
    ext i j : 1
    change PowerSeries.constantCoeff L (σ (Y i j)) = f (PowerSeries.constantCoeff K (Y i j))
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hCoeff, pow_zero, one_mul]
  have hDer : σ.mapMatrix (Y.map powerSeriesEuler) = Y'.map powerSeriesEuler := by
    ext i j : 1
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff L n (σ (powerSeriesEuler (Y i j))) =
      PowerSeries.coeff L n (powerSeriesEuler (σ (Y i j)))
    simp only [hCoeff, coeff_powerSeriesEuler, map_mul, map_natCast]
    ring
  have hConst : σ.mapMatrix ((PowerSeries.C K).mapMatrix M) =
      (PowerSeries.C L).mapMatrix (f.mapMatrix M) := by
    ext i j : 1
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff L n (σ (PowerSeries.C K (M i j))) =
      PowerSeries.coeff L n (PowerSeries.C L (f (M i j)))
    rw [hCoeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with h
    · rw [h, pow_zero, one_mul]
    · simp
  have hEq := congrArg σ.mapMatrix hY
  rw [map_sub, map_mul, map_mul, hDer, hConst] at hEq
  refine ⟨h₀, hEq, ?_, ?_⟩
  · intro H n i j
    change ‖PowerSeries.coeff L n (σ (H i j))‖ = _
    rw [hCoeff, norm_mul, norm_pow, norm_algebraMap']
  · intro H ha
    change matrixPowerSeriesRadius ((PowerSeries.rescale a).mapMatrix (H.map (PowerSeries.map f))) = _
    rw [matrixPowerSeriesRadius_rescale ha, matrixPowerSeriesRadius_map_algebraMap]

end EValuesFactorization
