import EValuesFactorization.ChristolLocalRadiusComparison
import EValuesFactorization.GenericFundamentalRadius
import EValuesFactorization.LocalEulerFundamentalMatrix

/-! The local radius comparison for normalized Gauss-point fundamental matrices. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {d : ℕ}

omit [IsUltrametricDist E] [CompleteSpace E] [CharZero E] in
/-- A constant matrix has infinite ordinary radius. -/
theorem matrixPowerSeriesRadius_const (A : Matrix (Fin d) (Fin d) E) :
    matrixPowerSeriesRadius ((PowerSeries.C E).mapMatrix A) = ⊤ := by
  apply top_unique
  exact le_iInf fun i => le_iInf fun j => (powerSeriesRadius_C (A i j)).ge

omit [CompleteSpace E] [CharZero E] in
/-- Multiplication by a constant invertible matrix preserves ordinary
convergence in both directions. -/
theorem matrixPowerSeriesRadius_mul_const_eq (Y : Matrix (Fin d) (Fin d) E⟦X⟧)
    (Q : (Matrix (Fin d) (Fin d) E)ˣ) :
    matrixPowerSeriesRadius (Y * (PowerSeries.C E).mapMatrix (Q : Matrix (Fin d) (Fin d) E)) =
      matrixPowerSeriesRadius Y := by
  let q := Units.map (PowerSeries.C E).mapMatrix.toMonoidHom Q
  have hq : matrixPowerSeriesRadius (q : Matrix (Fin d) (Fin d) E⟦X⟧) = ⊤ :=
    matrixPowerSeriesRadius_const _
  have hqi : matrixPowerSeriesRadius (↑q⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧) = ⊤ :=
    matrixPowerSeriesRadius_const _
  change matrixPowerSeriesRadius (Y * (q : Matrix (Fin d) (Fin d) E⟦X⟧)) = matrixPowerSeriesRadius Y
  have h₁ := min_le_matrixPowerSeriesRadius_mul Y (q : Matrix (Fin d) (Fin d) E⟦X⟧)
  have h₂ := min_le_matrixPowerSeriesRadius_mul (Y * (q : Matrix (Fin d) (Fin d) E⟦X⟧))
    (↑q⁻¹ : Matrix (Fin d) (Fin d) E⟦X⟧)
  rw [hq, min_eq_left le_top] at h₁
  rw [hqi, min_eq_left le_top, mul_assoc, q.mul_inv, mul_one] at h₂
  exact le_antisymm h₂ h₁

namespace TateDisk

variable {r : ℝ≥0} [Fact (0 < r)]

omit [CompleteSpace K] [CharZero E] in
/-- Taylor translation at the Gauss center carries the origin Euler equation
to the Euler equation in the translated coordinate. -/
theorem taylor_translateToGaussPoint_euler {t : E} (ht : IsGaussPoint (K := K) r t)
    (f : TateDisk K r) :
    let τ := (taylor r).comp (translateToGaussPoint ht)
    τ (euler f) = (PowerSeries.C E t + PowerSeries.X) * PowerSeries.derivative E (τ f) := by
  change taylor r (translateToGaussPoint ht (euler f)) =
    (PowerSeries.C E t + PowerSeries.X) * PowerSeries.derivative E (taylor r (translateToGaussPoint ht f))
  rw [translateToGaussPoint_euler, map_mul, taylor_derivative]
  congr 1
  change taylor r ((show GaussPolynomial E r from X + C t) : TateDisk E r) = _
  rw [taylor_coe, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

end TateDisk

variable {r : ℝ≥0} [Fact (0 < r)]

set_option maxHeartbeats 2200000 in
omit [CompleteSpace K] in
/-- The Christol gauge raises the capped normalized Gauss-point radius to the
power of the cover degree when the source radius is above the affine distance. -/
theorem capped_gaussEulerRadius_pow_of_christol_descent
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] [Fact (0 < r ^ p)] {ζ : K}
    (hζ : IsPrimitiveRoot (algebraMap K E ζ) p) (hu : ‖ζ‖₊ = 1) (ha : ‖algebraMap K E ζ‖₊ = 1)
    {t : E} (ht : IsGaussPoint (K := K) r t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (D : Matrix (Fin d) (Fin d) (TateDisk K (r ^ p)))
    (H : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (hSummable : ∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j)
    (hCov : (TateDisk.rotate hu).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r)) *
      christolRotationMatrix ζ (TateDisk.eulerFallingConnection G) = H)
    (hGauge : (TateDisk.expand K r p (Fact.out : p.Prime).pos).mapMatrix D *
      (H : Matrix (Fin d) (Fin d) (TateDisk K r)) =
        (H : Matrix (Fin d) (Fin d) (TateDisk K r)).map TateDisk.euler +
          (H : Matrix (Fin d) (Fin d) (TateDisk K r)) * G) :
    let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
    let τ' := (TateDisk.taylor (r ^ p)).comp
      (TateDisk.translateToGaussPoint (ht.pow (Fact.out : p.Prime).pos))
    let Y := localEulerFundamentalMatrix t (τ.mapMatrix G)
    let W := localEulerFundamentalMatrix (t ^ p) ((p : E)⁻¹ • τ'.mapMatrix D)
    (‖(algebraMap K E ζ - 1) * t‖₊ : ℝ≥0∞) < min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) →
      min ((r : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius W) =
        (min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p := by
  let τ := (TateDisk.taylor r).comp (TateDisk.translateToGaussPoint ht)
  have hp : p.Prime := Fact.out
  let τ' := (TateDisk.taylor (r ^ p)).comp (TateDisk.translateToGaussPoint (ht.pow hp.pos))
  let A := τ.mapMatrix G
  let D' := τ'.mapMatrix D
  let P := τ.mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r))
  let Y := localEulerFundamentalMatrix t A
  let W := localEulerFundamentalMatrix (t ^ p) ((p : E)⁻¹ • D')
  let χ := (formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
    (coeff_zero_frobeniusLocalCoordinate p t)).toRingHom
  let x := PowerSeries.C E t + PowerSeries.X
  let U := P * Y
  change (‖(algebraMap K E ζ - 1) * t‖₊ : ℝ≥0∞) < min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) →
    min ((r : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius W) =
      (min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p
  intro hAbove
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    rw [h, nnnorm_zero] at hn
    exact (Fact.out : 0 < r).ne' hn.symm
  have hDom : ‖(p : E)‖₊ * ‖t‖₊ ^ (p - 1) < r ^ (p - 1) :=
    TateDisk.frobeniusLocalCoordinate_dominance_of_root_distance hζ t
      (ENNReal.coe_lt_coe.mp (hAbove.trans_le (min_le_left _ _)))
  have hExpansion : τ.mapMatrix ((TateDisk.expand K r p hp.pos).mapMatrix D) = χ.mapMatrix D' := by
    ext i j : 1
    change TateDisk.taylor r (TateDisk.translateToGaussPoint ht (TateDisk.expand K r p hp.pos (D i j))) =
      χ (τ' (D i j))
    rw [TateDisk.translateToGaussPoint_expand_eq_localSubstitution ht hDom]
    exact TateDisk.taylor_nearPowerSubstitution _ hp.pos
      (gaussNNNorm_frobeniusLocalCoordinate p t Fact.out ht.nnnorm_eq.ge hDom)
      (gaussNNNorm_frobeniusLocalCoordinate_sub_X_pow_lt p t Fact.out ht.nnnorm_eq.ge hDom)
      (coeff_zero_frobeniusLocalCoordinate p t) (TateDisk.translateToGaussPoint (ht.pow hp.pos) (D i j))
  have hGauge' : χ.mapMatrix D' * P = x • formalMatrixDerivative P + P * A := by
    have h := congrArg τ.mapMatrix hGauge
    have hDerivative : τ.mapMatrix ((H : Matrix (Fin d) (Fin d) (TateDisk K r)).map TateDisk.euler) =
        x • formalMatrixDerivative P := by
      ext i j : 1
      let a := (H : Matrix (Fin d) (Fin d) (TateDisk K r)) i j
      change τ (TateDisk.euler a) = x * PowerSeries.derivative E (τ a)
      exact TateDisk.taylor_translateToGaussPoint_euler ht a
    rw [map_mul, hExpansion, map_add, hDerivative, map_mul] at h
    exact h
  have hY : x • formalMatrixDerivative Y = A * Y := localEulerFundamentalMatrix_equation ht₀ _
  have hU : x • formalMatrixDerivative U = χ.mapMatrix D' * U := by
    change x • matrixDerivative (PowerSeries.derivative E) (P * Y) = χ.mapMatrix D' * (P * Y)
    rw [matrixDerivative_mul, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
    change (x • formalMatrixDerivative P) * Y + P * (x • formalMatrixDerivative Y) = _
    rw [hY, ← mul_assoc, ← add_mul, ← hGauge', mul_assoc]
  have hW : (p : E) • ((PowerSeries.C E (t ^ p) + PowerSeries.X) • formalMatrixDerivative W) = D' * W := by
    rw [localEulerFundamentalMatrix_equation (pow_ne_zero _ ht₀), ← Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_smul]
  have hχW : x • formalMatrixDerivative (χ.mapMatrix W) = χ.mapMatrix D' * χ.mapMatrix W :=
    frobeniusLocalSubstitution_eulerEquation p hp.pos t D' W hW
  have hW₀ : (PowerSeries.constantCoeff E).mapMatrix (χ.mapMatrix W) = 1 := by
    rw [← localEulerFundamentalMatrix_constantCoeff (t ^ p) ((p : E)⁻¹ • D')]
    exact Matrix.ext fun i j => constantCoeff_formalPolynomialSubstitution
      (frobeniusLocalCoordinate p t) (coeff_zero_frobeniusLocalCoordinate p t) (W i j)
  have hNorm : χ.mapMatrix W = localEulerFundamentalMatrix t (χ.mapMatrix D') := by
    rw [eq_localEulerFundamentalMatrix_mul_constantCoeff ht₀ _ (χ.mapMatrix W) hχW,
      hW₀, map_one, mul_one]
  have hU₀ : IsUnit ((PowerSeries.constantCoeff E).mapMatrix U) := by
    have hP : IsUnit P := H.isUnit.map τ.mapMatrix
    exact (hP.mul (localEulerFundamentalMatrix_isUnit t A)).map (PowerSeries.constantCoeff E).mapMatrix
  obtain ⟨Q, hQ⟩ := hU₀
  let Z := W * (PowerSeries.C E).mapMatrix (Q : Matrix (Fin d) (Fin d) E)
  have hZ : χ.mapMatrix Z = U := by
    have hC : χ.mapMatrix ((PowerSeries.C E).mapMatrix (Q : Matrix (Fin d) (Fin d) E)) =
        (PowerSeries.C E).mapMatrix (Q : Matrix (Fin d) (Fin d) E) := by
      ext i j : 1
      exact (formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
        (coeff_zero_frobeniusLocalCoordinate p t)).commutes ((Q : Matrix (Fin d) (Fin d) E) i j)
    rw [show Z = W * (PowerSeries.C E).mapMatrix (Q : Matrix (Fin d) (Fin d) E) from rfl,
      map_mul, hC, hNorm, hQ]
    exact (eq_localEulerFundamentalMatrix_mul_constantCoeff ht₀ _ U hU).symm
  have hR := capped_local_radius_pow_of_christol_gauge p hζ hu ha ht G H Y Z hSummable hCov hY hZ.symm hAbove
  rw [show matrixPowerSeriesRadius Z = matrixPowerSeriesRadius W from
    matrixPowerSeriesRadius_mul_const_eq W Q] at hR
  exact hR

end EValuesFactorization
