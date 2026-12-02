import EValuesFactorization.ChristolWeakFrobeniusProjector
import EValuesFactorization.EulerGaugeDescent
import EValuesFactorization.PowerSeriesDownsamplingRadius

/-! The weak Frobenius projector yields a meromorphic descended connection. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [Fact (0 < (1 : ℝ≥0))] {r : ℕ}

/-- Christol's weak gauge descends to a connection with a common analytic
denominator nonzero at the center. The ordinary radius of the downsampled
solution is the `p`th power of the radius of the gauged solution. -/
theorem exists_meromorphicChristolConnection
    (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [Fact (0 < ((p : ℝ≥0)⁻¹))]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (G : Matrix (Fin r) (Fin r) (TateDisk K 1))
    (hSoluble : ∀ i j, 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (TateDisk.eulerFallingConnection G n i j) / (n.factorial : E))).radius)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (M : Matrix (Fin r) (Fin r) K) (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRoots : ∀ a ∈ M.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹))
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor 1).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    letI : Fact (0 < (1 : ℝ≥0) ^ p) := ⟨by simp⟩
    let H := christolFrobeniusMatrix p ζ (TateDisk.eulerFallingConnection G)
    let a := (H.map TateDisk.euler + H * G) * H.adjugate
    let b := H.det
    let Z := (TateDisk.taylor 1).mapMatrix H * Y
    let Y' := Y.map (downsamplePowerSeries p)
    ∃ D' : Matrix (Fin r) (Fin r) K⟦X⟧,
      D' * Y' = (p : K) • Y'.map powerSeriesEuler + Y' * (PowerSeries.C K).mapMatrix M ∧
      TateDisk.evalAtZero ((1 : ℝ≥0) ^ p) (TateDisk.downsample b) ≠ 0 ∧
      (∀ i j, TateDisk.taylor ((1 : ℝ≥0) ^ p) (TateDisk.downsample (a i j)) =
        TateDisk.taylor ((1 : ℝ≥0) ^ p) (TateDisk.downsample b) * D' i j) ∧
      ∀ i j, powerSeriesRadius (Y' i j) = powerSeriesRadius (Z i j) ^ p := by
  letI : Fact (0 < (1 : ℝ≥0) ^ p) := ⟨by simp⟩
  let H := christolFrobeniusMatrix p ζ (TateDisk.eulerFallingConnection G)
  let Z := (TateDisk.taylor 1).mapMatrix H * Y
  have hH₀ : (TateDisk.evalAtZero 1).mapMatrix H = 1 :=
    evalAtZero_christolFrobeniusMatrix_of_smallSpectrum p f hf G hSoluble hζ Y M hSplit hRoots hY hY₀
  have hc (i j : Fin r) (n : ℕ) :
      PowerSeries.coeff K n (Z i j) = if p ∣ n then PowerSeries.coeff K n (Y i j) else 0 :=
    coeff_christolFrobeniusMatrix_mul_of_smallSpectrum p f hf G hSoluble hζ Y M hSplit hRoots hY n i j
  have hs (i j : Fin r) (n : ℕ) (hn : ¬ p ∣ n) :
      PowerSeries.coeff K n (Z i j) = 0 := (hc i j n).trans (if_neg hn)
  have hdown : Z.map (downsamplePowerSeries p) = Y.map (downsamplePowerSeries p) := by
    apply Matrix.ext
    intro i j
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff K n (downsamplePowerSeries p (Z i j)) =
      PowerSeries.coeff K n (downsamplePowerSeries p (Y i j))
    rw [coeff_downsamplePowerSeries, coeff_downsamplePowerSeries, hc, if_pos (dvd_mul_right p n)]
  obtain ⟨D', hEquation, hDenom, hFraction⟩ := exists_meromorphicEulerGauge_descent
    (Fact.out : p.Prime).pos G H Y M hH₀ hY₀ hY hs
  rw [hdown] at hEquation
  refine ⟨D', hEquation, hDenom, hFraction, fun i j => ?_⟩
  change powerSeriesRadius ((Y.map (downsamplePowerSeries p)) i j) =
    powerSeriesRadius (Z i j) ^ p
  rw [← hdown]
  exact powerSeriesRadius_downsample_of_support (Fact.out : p.Prime).pos (Z i j) (hs i j)

end EValuesFactorization
