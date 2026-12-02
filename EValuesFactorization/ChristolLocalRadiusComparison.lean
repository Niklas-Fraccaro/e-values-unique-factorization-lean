import EValuesFactorization.ChristolLocalTransport
import EValuesFactorization.GaussEulerFallingRadius

/-! The local radius identity for the analytic Christol gauge. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

set_option maxHeartbeats 1800000 in
/-- The Christol gauge and the affine fixed-ring theorem compare the
convergence disks of a horizontal matrix and its formal Frobenius descendant. -/
theorem capped_local_radius_pow_of_christol_gauge
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] {ζ : K}
    (hζ : IsPrimitiveRoot (algebraMap K E ζ) p) (hu : ‖ζ‖₊ = 1) (ha : ‖algebraMap K E ζ‖₊ = 1)
    {t : E} (ht : IsGaussPoint (K := K) r t) (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (H : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (Y Z : Matrix (Fin d) (Fin d) E⟦X⟧)
    (hSummable : ∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j)
    (hCov : (TateDisk.rotate hu).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r)) *
      christolRotationMatrix ζ (TateDisk.eulerFallingConnection G) = H)
    (hY : let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
      (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative Y = τ.mapMatrix G * Y)
    (hHZ : let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
      τ.mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r)) * Y =
        (formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
          (coeff_zero_frobeniusLocalCoordinate p t)).toRingHom.mapMatrix Z)
    (hAbove : (‖(algebraMap K E ζ - 1) * t‖₊ : ℝ≥0∞) < min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y)) :
    min ((r : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius Z) =
      (min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p := by
  let a := algebraMap K E ζ
  let ω := ‖(a - 1) * t‖₊
  let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
  let B := christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)
  let χ := (formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
    (coeff_zero_frobeniusLocalCoordinate p t)).toRingHom
  have hp : p.Prime := Fact.out
  have hLocal (s : ℝ≥0) (hs : ω < s) (hs₁ : s ≤ r) :
      letI : Fact (0 < s) := ⟨(zero_le ω).trans_lt hs⟩
      letI : Fact (0 < s ^ p) := ⟨pow_pos ((zero_le ω).trans_lt hs) p⟩
      (∃ V : Matrix (Fin d) (Fin d) (TateDisk E s), (TateDisk.taylor s).mapMatrix V = Y) ↔
        ∃ W : Matrix (Fin d) (Fin d) (TateDisk E (s ^ p)), (TateDisk.taylor (s ^ p)).mapMatrix W = Z := by
    letI : Fact (0 < s) := ⟨(zero_le ω).trans_lt hs⟩
    letI : Fact (0 < s ^ p) := ⟨pow_pos ((zero_le ω).trans_lt hs) p⟩
    let σ := (TateDisk.restrict (K := E) hs₁).comp (TateDisk.translateToGaussPoint ht)
    let T : Matrix (Fin d) (Fin d) (TateDisk E s) →+* Matrix (Fin d) (Fin d) E⟦X⟧ :=
      (TateDisk.taylor (K := E) s).mapMatrix
    let R := TateDisk.affineRootRotation ha hs.le
    let Q := σ.mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r))
    let U := σ.mapMatrix (↑H⁻¹ : Matrix (Fin d) (Fin d) (TateDisk K r))
    have hQU : Q * U = 1 := by rw [← map_mul σ.mapMatrix, H.mul_inv, map_one]
    have hUQ : U * Q = 1 := by rw [← map_mul σ.mapMatrix, H.inv_mul, map_one]
    have hτ (A : Matrix (Fin d) (Fin d) (TateDisk K r)) : T (σ.mapMatrix A) = τ.mapMatrix A :=
      Matrix.ext fun i j => TateDisk.taylor_restrict hs₁ (TateDisk.translateToGaussPoint ht (A i j))
    have hst : s ≤ ‖t‖₊ := hs₁.trans_eq ht.nnnorm_eq.symm
    have hDom := TateDisk.frobeniusLocalCoordinate_dominance_of_root_distance hζ t hs
    have hFixed :=
      TateDisk.exists_taylorMapMatrix_eq_iff_frobeniusAffineInvariant_pullback hζ ha hs.le hst hDom Z
    change (∃ V : Matrix (Fin d) (Fin d) (TateDisk E s), T V = Y) ↔ _
    constructor
    · rintro ⟨V, hV⟩
      have hEq := TateDisk.localEulerEquation_of_taylor_solution ht hs₁ G V Y hV hY
      have hBV : σ.mapMatrix B * V = R.mapMatrix V :=
        christolRotationMatrix_mul_localSolution ht hs₁ ζ ha hs G V hSummable hEq
      have hCovQ : R.mapMatrix Q * σ.mapMatrix B = Q := by
        have hσR : R.mapMatrix Q = σ.mapMatrix
            ((TateDisk.rotate hu).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r))) :=
          Matrix.ext fun i j =>
            (TateDisk.restrict_translateToGaussPoint_rotate ht hs₁ hu ha hs.le ((H : Matrix _ _ _) i j)).symm
        rw [hσR, ← map_mul, hCov]
      apply hFixed.mpr
      refine ⟨Q * V, ?_, ?_⟩
      · rw [map_mul, ← hBV, ← mul_assoc, hCovQ]
      · rw [map_mul, hV, hτ]
        exact hHZ
    · intro h
      obtain ⟨A, _, hA⟩ := hFixed.mp h
      refine ⟨U * A, ?_⟩
      change T A = χ.mapMatrix Z at hA
      change T (U * A) = Y
      rw [map_mul, hA, ← hHZ, ← hτ, ← mul_assoc, ← map_mul, hUQ, map_one, one_mul]
  apply capped_radius_eq_pow_of_local_comparisons_at_radius hp.pos hAbove
  · intro s hs hs₁ hRadius
    letI : Fact (0 < s) := ⟨(zero_le ω).trans_lt hs⟩
    letI : Fact (0 < s ^ p) := ⟨pow_pos ((zero_le ω).trans_lt hs) p⟩
    obtain ⟨A, hA⟩ := (hLocal s hs hs₁).mp (TateDisk.exists_taylorMapMatrix_eq_of_lt_radius Y hRadius)
    rw [← hA, ← ENNReal.coe_pow]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix A
  · intro s hs hs₁ hRadius
    letI : Fact (0 < s) := ⟨(zero_le ω).trans_lt hs⟩
    letI : Fact (0 < s ^ p) := ⟨pow_pos ((zero_le ω).trans_lt hs) p⟩
    rw [← ENNReal.coe_pow] at hRadius
    obtain ⟨A, hA⟩ := (hLocal s hs hs₁).mpr (TateDisk.exists_taylorMapMatrix_eq_of_lt_radius Z hRadius)
    rw [← hA]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix A

end EValuesFactorization
