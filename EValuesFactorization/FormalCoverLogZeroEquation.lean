import EValuesFactorization.FormalCoverLogGauge

/-! The precise Euler equation of the Laurent factor of a lifted frame. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Polynomial Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => Polynomial (LaurentSeries k)

theorem formalLaurentLogDerivation_constantCoeff
    (q : ℕ) (hq : q ≠ 0) (p : B) :
    (formalLaurentLogDerivation q p).coeff 0 =
      algebraMap k L ((q : k)⁻¹) * laurentEuler (p.coeff 0) + p.derivative.coeff 0 := by
  have hq' : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hScale : (single (0 : ℤ) ((q : k)⁻¹) : L) * single (0 : ℤ) (q : k) = 1 := by
    rw [single_mul_single, add_zero, inv_mul_cancel₀ hq', single_zero_one]
  have hCoeff : p.derivative.coeff 0 = p.coeff 1 := by
    rw [Polynomial.coeff_derivative]
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one]
  change (algebraMap k B ((q : k)⁻¹) * logPolynomialEuler (q : k) p).coeff 0 = _
  rw [formalLaurentLog_algebraMap, Polynomial.coeff_C_mul, logPolynomialEuler_coeff, hCoeff,
    LaurentSeries.algebraMap_apply, C_apply]
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one, mul_add, ← mul_assoc, hScale, one_mul]

/-- Evaluation at log zero preserves the exact horizontal equation after
inserting the nilpotent right-hand residue. -/
theorem formalCoverLogZero_eulerEquation
    (q : ℕ) (hq : q ≠ 0) (U : Matrix ι ι L) (Y : Matrix ι ι B) (N : Matrix ι ι k)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y = U.map Polynomial.C * Y)
    (hLog : Y.map Polynomial.derivative = Y * N.map (algebraMap k B)) :
    let C₀ := Y.map (Polynomial.constantCoeff (R := L))
    (algebraMap k L ((q : k)⁻¹)) • C₀.map laurentEuler + C₀ * N.map (algebraMap k L) = U * C₀ := by
  let e := Polynomial.constantCoeff (R := L)
  let C₀ := e.mapMatrix Y
  have hConst : e.mapMatrix (U.map Polynomial.C) = U :=
    Matrix.ext fun i j => Polynomial.coeff_C_zero
  have hScalar : e.mapMatrix (N.map (algebraMap k B)) = N.map (algebraMap k L) := by
    apply Matrix.ext
    intro i j
    change (algebraMap k B (N i j)).coeff 0 = algebraMap k L (N i j)
    rw [formalLaurentLog_algebraMap, Polynomial.coeff_C_zero,
      LaurentSeries.algebraMap_apply, C_apply]
  have hEval : e.mapMatrix (matrixDerivative (formalLaurentLogDerivation q) Y) =
      (algebraMap k L ((q : k)⁻¹)) • C₀.map laurentEuler + e.mapMatrix (Y.map Polynomial.derivative) :=
    Matrix.ext fun i j => formalLaurentLogDerivation_constantCoeff q hq (Y i j)
  have h := congrArg e.mapMatrix hY
  rw [hEval, hLog, map_mul, hScalar, map_mul, hConst] at h
  exact h

/-- The Laurent factor of a horizontal frame is a matrix unit satisfying a
cleared Euler equation with the original connection and a nilpotent residue. -/
theorem exists_formalCoverLogZero_eulerEquation
    (q : ℕ) (hq : q ≠ 0) (U : Matrix ι ι L) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = U.map Polynomial.C * Y.val) :
    ∃ (C₀ : (Matrix ι ι L)ˣ) (N : Matrix ι ι k), IsNilpotent N ∧
      C₀.val = Y.val.map (Polynomial.constantCoeff (R := L)) ∧
      (algebraMap k L ((q : k)⁻¹)) • C₀.val.map laurentEuler + C₀.val * N.map (algebraMap k L) = U * C₀.val := by
  obtain ⟨N, hN, hLog⟩ := exists_nilpotentLogGenerator_of_formalCoverFrame q hq U Y hY
  let C₀ := Units.map (Polynomial.constantCoeff (R := L)).mapMatrix.toMonoidHom Y
  exact ⟨C₀, N, hN, rfl, formalCoverLogZero_eulerEquation q hq U Y.val N hY hLog⟩

set_option maxHeartbeats 1200000 in
/-- A polynomial clearing of the original connection clears the same Laurent
frame after converting from the normalized logarithmic derivation to Euler. -/
theorem exists_formalCoverLogZero_clearedEulerEquation
    (q : ℕ) (hq : q ≠ 0) (U : Matrix ι ι L) (T : k[X]) (V : Matrix ι ι k[X])
    (hClear : algebraMap k[X] L T • U = (algebraMap k[X] L).mapMatrix V)
    (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalLaurentLogDerivation q) Y.val = U.map Polynomial.C * Y.val) :
    ∃ (C₀ : (Matrix ι ι L)ˣ) (N : Matrix ι ι k), IsNilpotent N ∧
      C₀.val = Y.val.map (Polynomial.constantCoeff (R := L)) ∧
      algebraMap k[X] L T • (C₀.val.map laurentEuler + C₀.val * (HahnSeries.C : k →+* L).mapMatrix N) =
        (algebraMap k[X] L).mapMatrix ((q : k) • V) * C₀.val := by
  obtain ⟨C₀, N, hN, hC₀, hEq⟩ := exists_formalCoverLogZero_eulerEquation q hq U Y hY
  refine ⟨C₀, (q : k) • N, hN.smul _, hC₀, ?_⟩
  let r := algebraMap k L
  have hr : r (q : k) * r ((q : k)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq), map_one]
  have hResidue : r (q : k) • r.mapMatrix N = (HahnSeries.C : k →+* L).mapMatrix ((q : k) • N) := by
    apply Matrix.ext
    intro i j
    change r (q : k) * r (N i j) = HahnSeries.C ((q : k) * N i j)
    rw [← map_mul, LaurentSeries.algebraMap_apply]
  have hNumerator : r (q : k) • (algebraMap k[X] L).mapMatrix V =
      (algebraMap k[X] L).mapMatrix ((q : k) • V) := by
    apply Matrix.ext
    intro i j
    change r (q : k) * algebraMap k[X] L (V i j) = algebraMap k[X] L ((q : k) • V i j)
    have hCoeffMap : algebraMap k[X] L (algebraMap k k[X] (q : k)) = r (q : k) := by
      change algebraMap k[X] L (Polynomial.C (q : k)) = algebraMap k L (q : k)
      rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, ofPowerSeries_C,
        LaurentSeries.algebraMap_apply]
    calc
      _ = algebraMap k[X] L (algebraMap k k[X] (q : k)) * algebraMap k[X] L (V i j) := by rw [hCoeffMap]
      _ = algebraMap k[X] L (algebraMap k k[X] (q : k) * V i j) := (map_mul _ _ _).symm
      _ = _ := congrArg (algebraMap k[X] L) (Algebra.smul_def (q : k) (V i j)).symm
  have hScaled := congrArg (fun M : Matrix ι ι L => r (q : k) • M) hEq
  change r (q : k) • (r ((q : k)⁻¹) • C₀.val.map laurentEuler + C₀.val * r.mapMatrix N) =
    r (q : k) • (U * C₀.val) at hScaled
  have hRightScale : r (q : k) • (C₀.val * r.mapMatrix N) = C₀.val * (r (q : k) • r.mapMatrix N) :=
    (Algebra.mul_smul_comm (r (q : k)) C₀.val (r.mapMatrix N)).symm
  rw [smul_add, smul_smul, hr, one_smul, hRightScale, hResidue,
    ← Algebra.smul_mul_assoc (r (q : k)) U C₀.val] at hScaled
  have hScalarComm : algebraMap k[X] L T • (r (q : k) • U) =
      r (q : k) • (algebraMap k[X] L T • U) := by
    simp only [smul_smul]
    rw [mul_comm (algebraMap k[X] L T) (r (q : k))]
  rw [hScaled, ← Algebra.smul_mul_assoc (algebraMap k[X] L T) (r (q : k) • U) C₀.val,
    hScalarComm,
    hClear, hNumerator]

end EValuesFactorization
