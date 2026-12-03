import EValuesFactorization.FormalInfinityFractionSpectrum
import EValuesFactorization.PhaseConnectionIndependence
import Stage15TwoSidedDeterminantClassification
import MatrixDualBinomial

/-! Independent homogeneous coefficient columns give a unit formal infinity frame. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix BigOperators

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries K
local notation "B" => Polynomial L
local notation "E" => RatFunc L
local notation "e" => (algebraMap B E)

local instance (priority := 2500) infinityCoefficientFrameLaurentModule : Module L L := Semiring.toModule
local instance (priority := 2500) infinityCoefficientFramePolynomialModule : Module K B := Algebra.toModule
local instance (priority := 2500) infinityCoefficientFrameFieldModule : Module E E := Semiring.toModule
local instance (priority := 2500) infinityCoefficientFrameVectorModule (r : ℕ) :
    Module E (Fin r → E) := Pi.Function.module (Fin r) E E
local instance (priority := 3000) infinityCoefficientFrameVectorHSMul (r : ℕ) :
    HSMul E (Fin r → E) (Fin r → E) where
  hSMul a v i := a * v i
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 85000

/-- A nonzero coefficient determinant is a unit already in the finite-log
ring. The two-sided equation makes its scalar trace coefficient log-free. -/
theorem isUnit_formalInfinityCoefficientFrame_of_det (q : ℕ) (hq : 0 < q)
    (A : Matrix ι ι L) (slope : ι → K) (Y : Matrix ι ι B) (hDet : Y.det ≠ 0)
    (hD : matrixDerivative (formalInfinityLaurentLogDerivation q) Y =
      A.map Polynomial.C * Y - Y * Matrix.diagonal (fun j => algebraMap K B (slope j))) : IsUnit Y := by
  let w : L := single (q : ℤ) 1
  let c := A.trace - ∑ j : ι, algebraMap K L (slope j)
  have hw : w ≠ 0 := single_ne_zero one_ne_zero
  have h := derivation_det_two_sided (formalInfinityLaurentLogDerivation (k := K) q)
    (A.map Polynomial.C) (Matrix.diagonal (fun j => algebraMap K B (slope j))) Y hD
  have hTraceA : (A.map Polynomial.C).trace = Polynomial.C A.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  have hTraceS : (Matrix.diagonal (fun j => algebraMap K B (slope j))).trace =
      Polynomial.C (∑ j : ι, algebraMap K L (slope j)) := by
    simp only [Matrix.trace_diagonal, Polynomial.algebraMap_apply, map_sum]
  rw [hTraceA, hTraceS, ← map_sub] at h
  change -Polynomial.C w * formalLaurentLogDerivation q Y.det = Polynomial.C c * Y.det at h
  have hInv : -Polynomial.C w * Polynomial.C (-(w⁻¹ * c)) = Polynomial.C c := by
    rw [← Polynomial.C_neg, ← Polynomial.C_mul, neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
  have hEuler : formalLaurentLogDerivation q Y.det = Polynomial.C (-(w⁻¹ * c)) * Y.det := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hw))
    rw [← mul_assoc, hInv]
    exact h
  exact (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_formalLogScalar_of_differential q hq.ne' _ hDet hEuler)

/-- An exact coefficient matrix with independent columns within each phase
is invertible in the Laurent-log ring. -/
theorem isUnit_formalInfinityCoefficientFrame_of_phaseIndependence (q : ℕ) (hq : 0 < q) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) L) (slope : Fin r → K) (Y : Matrix (Fin r) (Fin r) B)
    (hD : matrixDerivative (formalInfinityLaurentLogDerivation q) Y =
      A.map Polynomial.C * Y - Y * Matrix.diagonal (fun j => algebraMap K B (slope j)))
    (hConst : ∀ (a : K) (s : Finset (Fin r)) (c : Fin r → K),
      (∀ j ∈ s, c j ≠ 0 → slope j = a) →
      (∀ i, ∑ j ∈ s, c j • Y i j = 0) → ∀ j ∈ s, c j = 0) : IsUnit Y := by
  classical
  let Y' := Y.map e
  let A' := (A.map Polynomial.C).map e
  let d : Derivation K E E := formalInfinityAmbientDerivation q hq
  let ψ : B →ₐ[K] E := stage38_logAmbient
  let D := (matrixDualColumn d A').toAddMonoidHom
  have hCalc (i j : Fin r) : d (Y' i j) = (A' * Y') i j - (Y' i j) * algebraMap K E (slope j) := by
    have h : formalInfinityLaurentLogDerivation q (Y i j) =
        (A.map Polynomial.C * Y) i j - Y i j * algebraMap K B (slope j) := by
      have h := congrArg (fun M : Matrix (Fin r) (Fin r) B => M i j) hD
      simpa only [matrixDerivative_apply, Matrix.sub_apply, Matrix.mul_diagonal] using h
    have he := congrArg (fun b : B => e b) h
    have hs (a : K) : e (algebraMap K B a) = algebraMap K E a := ψ.commutes a
    simpa only [← formalInfinityAmbientDerivation_to_field q hq, map_sub, Matrix.mul_apply,
      map_sum, map_mul, hs, Y', A', Matrix.map_apply, d] using he
  have hLeibniz (a : E) (w : Fin r → E) : D (a • w) = d a • w + a • D w := by
    funext j
    change d (a * w j) - (∑ i, A' j i * (a * w i)) = d a * w j + a * (d (w j) - ∑ i, A' j i * w i)
    have hSum : (∑ i, A' j i * (a * w i)) = a * ∑ i, A' j i * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [Derivation.leibniz, hSum]
    simp only [smul_eq_mul]
    ring
  have hPhase (j : Fin r) : D (Y'.col j) = -algebraMap K E (slope j) • Y'.col j := by
    funext i
    change d (Y' i j) - (A' * Y') i j = -algebraMap K E (slope j) * Y' i j
    rw [hCalc]
    ring
  have hC (a : K) (s : Finset (Fin r)) (c : Fin r → K)
      (hs : ∀ j ∈ s, c j ≠ 0 → slope j = a)
      (hc : ∑ j ∈ s, algebraMap K E (c j) • Y'.col j = 0) : ∀ j ∈ s, c j = 0 := by
    apply hConst a s c hs
    intro i
    apply RatFunc.algebraMap_injective L
    have hi := congrArg (fun w : Fin r → E => w i) hc
    change (_ : Fin r → E) i = 0 at hi
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply] at hi
    have hMap (c : K) (b : B) : e (c • b) = algebraMap K E c * e b := by
      rw [Algebra.smul_def, map_mul]
      exact congrArg (fun z : E => z * e b) (ψ.commutes c)
    simpa only [Y', Matrix.map_apply, map_sum, hMap, map_zero, smul_eq_mul] using hi
  have hIndependent : LinearIndependent E Y'.col :=
    linearIndependent_of_phaseConnectionVectors d D hLeibniz slope Y'.col hPhase
      (formalInfinityAmbientDerivation_eigen q hq) hC
  have hUnit : IsUnit Y' := Matrix.linearIndependent_cols_iff_isUnit.mp hIndependent
  have hDet' : Y'.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Y').mp hUnit)
  have hDet : Y.det ≠ 0 := by
    intro h
    apply hDet'
    change ((e : B →+* E).mapMatrix Y).det = 0
    rw [← RingHom.map_det, h, map_zero]
  exact isUnit_formalInfinityCoefficientFrame_of_det q hq A slope Y hDet hD

end EValuesFactorization
