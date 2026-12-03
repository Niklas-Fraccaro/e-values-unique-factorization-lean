import EValuesFactorization.FormalCoverLogGauge
import Stage15DeterminantNonvanishing
import Stage38SourceDifferentialTransport

/-! An invertible formal differential frame that is polynomial in the logarithm has Laurent determinant. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "E" => RatFunc S

local instance (priority := 2500) : Module P P := Semiring.toModule
local instance (priority := 2500) : Module K P := Algebra.toModule

private theorem formalLogDerivative_topCoefficient (q : ℕ) (p : P) :
    (formalLaurentLogDerivation q p).coeff p.natDegree =
      (formalLaurentLogDerivation q (Polynomial.C p.leadingCoeff)).coeff 0 := by
  have hTop : p.coeff (p.natDegree + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  change ((algebraMap K P ((q : K)⁻¹)) * logPolynomialEuler (q : K) p).coeff p.natDegree =
    ((algebraMap K P ((q : K)⁻¹)) * logPolynomialEuler (q : K) (Polynomial.C p.leadingCoeff)).coeff 0
  simp only [Polynomial.algebraMap_apply, logPolynomialEuler, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, coefficientEuler_coeff, Polynomial.coeff_derivative, hTop, zero_mul,
    mul_zero, add_zero, Polynomial.coeff_natDegree, Polynomial.derivative_C, Polynomial.coeff_zero,
    Polynomial.coeff_C_zero]

private theorem formalLogDerivative_C (q : ℕ) (c : S) :
    formalLaurentLogDerivation q (Polynomial.C c) =
      Polynomial.C ((formalLaurentLogDerivation q (Polynomial.C c)).coeff 0) := by
  have hC : formalLaurentLogDerivation q (Polynomial.C c) =
      Polynomial.C (algebraMap K S ((q : K)⁻¹) * laurentEuler c) := by
    change algebraMap K P ((q : K)⁻¹) * logPolynomialEuler (q : K) (Polynomial.C c) = _
    rw [logPolynomialEuler_C, Polynomial.algebraMap_apply, Polynomial.C_mul]
  rw [hC, Polynomial.coeff_C_zero]

/-- Every nonzero polynomial-log solution of a scalar, log-free Euler equation
lies in the Laurent coefficient field. -/
theorem isUnit_formalLogScalar_of_differential (q : ℕ) (hq : q ≠ 0) (a : S) {p : P}
    (hp : p ≠ 0) (hD : formalLaurentLogDerivation q p = Polynomial.C a * p) : IsUnit p := by
  let c := p.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hDc : formalLaurentLogDerivation q (Polynomial.C c) = Polynomial.C a * Polynomial.C c := by
    calc
      _ = Polynomial.C ((formalLaurentLogDerivation q p).coeff p.natDegree) := by
        rw [formalLogDerivative_topCoefficient q p]
        exact formalLogDerivative_C q c
      _ = _ := by rw [hD, Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, map_mul]
  let e : P →ₐ[K] E := stage38_logAmbient
  let D := formalAmbientDerivation (k := K) q hq
  have hDp : D (e p) = e (Polynomial.C a) * e p := by
    change formalAmbientDerivation q hq (algebraMap P E p) = _
    rw [formalLaurentLogDerivation_to_field, hD, map_mul]
    rfl
  have hDc' : D (e (Polynomial.C c)) = e (Polynomial.C a) * e (Polynomial.C c) := by
    change formalAmbientDerivation q hq (algebraMap P E (Polynomial.C c)) = _
    rw [formalLaurentLogDerivation_to_field, hDc, map_mul]
    rfl
  have hDen : e (Polynomial.C c) ≠ 0 :=
    (map_ne_zero_iff e stage38_logAmbient_injective).mpr ((map_ne_zero Polynomial.C).mpr hc)
  have hRatio : D (e p / e (Polynomial.C c)) = 0 := by
    rw [Derivation.leibniz_div, hDp, hDc']
    simp only [smul_eq_mul]
    ring
  obtain ⟨b, hb⟩ := (formalAmbientDerivation_constants q hq _).mp hRatio
  have hEq : e p = e (Polynomial.C (algebraMap K S b * c)) := by
    have hScalar : e (Polynomial.C (algebraMap K S b)) = algebraMap K E b := e.commutes b
    rw [Polynomial.C_mul, map_mul e, hScalar, hb, div_mul_cancel₀ _ hDen]
  have hConst : p = Polynomial.C (algebraMap K S b * c) := stage38_logAmbient_injective hEq
  rw [hConst]
  exact (isUnit_iff_ne_zero.mpr (fun h => hp (hConst.trans (by rw [h, map_zero])))).map Polynomial.C

/-- A matrix which is invertible over the Laurent-log fraction field and
solves a log-free Euler system is already invertible over the polynomial-log ring. -/
theorem isUnit_formalLogFrame_of_differential (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι S) (Y : Matrix ι ι P) (hY : Y.det ≠ 0)
    (hD : matrixDerivative (formalLaurentLogDerivation q) Y = A.map Polynomial.C * Y) :
    IsUnit Y := by
  have hDet := derivation_det_eq_trace_mul (formalLaurentLogDerivation q) (A.map Polynomial.C) Y hD
  have hTrace : (A.map Polynomial.C).trace = Polynomial.C A.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  rw [hTrace] at hDet
  exact (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_formalLogScalar_of_differential q hq A.trace hY hDet)

/-- Evaluating an actual formal fundamental matrix at log zero produces the
Laurent prefactor. The residual matrix accounts for the log derivative. -/
theorem exists_laurentEuler_of_formalLogFrame (q : ℕ) (hq : q ≠ 0)
    (A : Matrix ι ι S) (Y : Matrix ι ι P) (hY : Y.det ≠ 0)
    (hD : matrixDerivative (formalLaurentLogDerivation q) Y = A.map Polynomial.C * Y) :
    ∃ (V : (Matrix ι ι S)ˣ) (M : Matrix ι ι K), IsNilpotent M ∧
      V.val = Y.map (fun p => p.coeff 0) ∧
      V.val.map laurentEuler + V.val * M.map (algebraMap K S) =
        algebraMap K S (q : K) • A * V.val := by
  obtain ⟨U, hU⟩ := isUnit_formalLogFrame_of_differential q hq A Y hY hD
  have hDU : matrixDerivative (formalLaurentLogDerivation q) U.val = A.map Polynomial.C * U.val := by
    rw [hU]
    exact hD
  obtain ⟨N, hN, hLog⟩ := exists_nilpotentLogGenerator_of_formalCoverFrame q hq A U hDU
  let e : P →+* S := Polynomial.constantCoeff
  let V := Units.map e.mapMatrix.toMonoidHom U
  let c := algebraMap K S (q : K)
  let M := (q : K) • N
  have hM : IsNilpotent M := hN.smul (q : K)
  have hc : c ≠ 0 := (map_ne_zero (algebraMap K S)).mpr (Nat.cast_ne_zero.mpr hq)
  have hNMap : e.mapMatrix (N.map (algebraMap K P)) = N.map (algebraMap K S) := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (algebraMap K S (N i j))).coeff 0 = _
    exact Polynomial.coeff_C_zero
  have hLogOne : (U.val.map fun p => p.coeff 1) = V.val * N.map (algebraMap K S) := by
    have h := congrArg e.mapMatrix hLog
    rw [map_mul, hNMap] at h
    convert h using 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, RingHom.mapMatrix_apply, e, Polynomial.constantCoeff_apply,
      Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  have hLeft (p : P) : c * (formalLaurentLogDerivation q p).coeff 0 =
      laurentEuler (p.coeff 0) + c * p.coeff 1 := by
    change c * (algebraMap K P ((q : K)⁻¹) * logPolynomialEuler (q : K) p).coeff 0 = _
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, map_inv₀, ← mul_assoc,
      show algebraMap K S (q : K) = c from rfl, mul_inv_cancel₀ hc, one_mul,
      logPolynomialEuler_coeff, zero_add, Nat.cast_zero, zero_add, mul_one]
    have hcSingle : c = single (0 : ℤ) (q : K) := by
      simp only [c, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    rw [hcSingle]
  refine ⟨V, M, hM, by change e.mapMatrix U.val = _; rw [hU]; rfl, ?_⟩
  have hEval := congrArg e.mapMatrix hDU
  rw [map_mul] at hEval
  apply Matrix.ext
  intro i j
  have h := congrArg (fun Z : Matrix ι ι S => c • Z i j) hEval
  have hR : e.mapMatrix (A.map Polynomial.C) = A := Matrix.ext fun _ _ => Polynomial.coeff_C_zero
  rw [hR] at h
  change c * (formalLaurentLogDerivation q (U.val i j)).coeff 0 = c * (A * V.val) i j at h
  rw [hLeft, show (U.val i j).coeff 1 = (V.val * N.map (algebraMap K S)) i j from
    congrArg (fun Z : Matrix ι ι S => Z i j) hLogOne] at h
  have hScale (a b : ι) : algebraMap K S (M a b) = c * algebraMap K S (N a b) := by
    change algebraMap K S ((q : K) * N a b) = c * algebraMap K S (N a b)
    exact map_mul _ _ _
  have hProduct : (V.val * M.map (algebraMap K S)) i j =
      c * (V.val * N.map (algebraMap K S)) i j := by
    simp only [Matrix.mul_apply, Matrix.map_apply, hScale, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_left_comm _ _ _
  have hRProduct : ((c • A) * V.val) i j = c * (A * V.val) i j := by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  change laurentEuler ((U.val i j).coeff 0) + (V.val * M.map (algebraMap K S)) i j =
    ((c • A) * V.val) i j
  rw [hProduct, hRProduct]
  exact h

end EValuesFactorization
