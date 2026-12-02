import EValuesFactorization.FrobeniusAffineMatrixRadius
import EValuesFactorization.GenericODESolution
import EValuesFactorization.LocalEulerFallingConnection
import EValuesFactorization.TateHasseDerivative

/-! The falling Euler coefficients evaluated at a Gauss point give its Taylor radius. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

private theorem taylor_ofPolynomial_localEulerCoordinate {s : ℝ≥0} [Fact (0 < s)] (t : E) :
    taylor s (ofPolynomial (r := s) (X + C t)) = PowerSeries.C E t + PowerSeries.X := by
  change taylor s ((show GaussPolynomial E s from X + C t) : TateDisk E s) = _
  rw [taylor_coe, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]

/-- A translated formal Euler equation restricts to the corresponding
analytic identity on every disk of convergence of the solution. -/
theorem localEulerEquation_of_taylor_solution {s : ℝ≥0} [Fact (0 < s)] {t : E}
    (ht : IsGaussPoint (K := K) r t) (hs : s ≤ r)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (V : Matrix (Fin d) (Fin d) (TateDisk E s)) (Y : Matrix (Fin d) (Fin d) E⟦X⟧)
    (hV : (taylor s).mapMatrix V = Y)
    (hY : let τ := (taylor r).comp (translateToGaussPoint ht)
      (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative Y = τ.mapMatrix G * Y) :
    let σ := (restrict (K := E) hs).comp (translateToGaussPoint ht)
    ofPolynomial (r := s) (X + C t) • V.map derivative = σ.mapMatrix G * V := by
  let σ := (restrict (K := E) hs).comp (translateToGaussPoint ht)
  let τ := (taylor r).comp (translateToGaussPoint ht)
  let T : Matrix (Fin d) (Fin d) (TateDisk E s) →+* Matrix (Fin d) (Fin d) E⟦X⟧ :=
    (taylor s).mapMatrix
  let x : TateDisk E s := ofPolynomial (X + C t)
  apply Matrix.map_injective (taylor_injective s)
  change T (x • V.map derivative) = T (σ.mapMatrix G * V)
  have hD : T (V.map derivative) = formalMatrixDerivative Y := by
    rw [← hV]
    exact Matrix.ext fun i j => taylor_derivative (V i j)
  have hSmul : T (x • V.map derivative) = taylor s x • T (V.map derivative) :=
    Matrix.ext fun i j => (taylor s).map_mul x (derivative (V i j))
  have hG : T (σ.mapMatrix G) = τ.mapMatrix G :=
    Matrix.ext fun i j => taylor_restrict hs (translateToGaussPoint ht (G i j))
  rw [hSmul, taylor_ofPolynomial_localEulerCoordinate, hD, map_mul, hG, hV]
  exact hY

variable [CharZero E]

/-- Evaluation of the falling Euler connection gives the normalized solution
coefficient, multiplied by the factorial and the coordinate power. -/
theorem evalGaussPoint_eulerFallingConnection (s : ℝ≥0) [Fact (0 < s)] {t : E}
    (ht : IsGaussPoint (K := K) r t) (hs : s ≤ r)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (Y : Matrix (Fin d) (Fin d) E⟦X⟧)
    (hRadius : (s : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : let τ := (taylor r).comp (translateToGaussPoint ht)
      (PowerSeries.C E t + PowerSeries.X) • formalMatrixDerivative Y = τ.mapMatrix G * Y)
    (hY₀ : (PowerSeries.constantCoeff E).mapMatrix Y = 1) (n : ℕ) (i j : Fin d) :
    evalGaussPoint ht (eulerFallingConnection G n i j) / (n.factorial : E) =
      t ^ n * PowerSeries.coeff E n (Y i j) := by
  obtain ⟨V, hV⟩ := exists_taylorMapMatrix_eq_of_lt_radius Y hRadius
  let σ := (restrict (K := E) hs).comp (translateToGaussPoint ht)
  let x : TateDisk E s := ofPolynomial (X + C t)
  let e := evalAtZero (K := E) s
  have hEq : x • V.map derivative = σ.mapMatrix G * V :=
    localEulerEquation_of_taylor_solution ht hs G V Y hV hY
  have hV₀ : e.mapMatrix V = 1 := by
    rw [← hY₀, ← hV]
    exact Matrix.ext fun k l => (constantCoeff_taylor s (V k l)).symm
  have hx : e x = t := by
    rw [← constantCoeff_taylor, taylor_ofPolynomial_localEulerCoordinate]
    simp
  have hEvalσ (g : TateDisk K r) : e (σ g) = evalGaussPoint ht g := by
    change e (restrict hs (translateToGaussPoint ht g)) = _
    rw [← constantCoeff_taylor, taylor_restrict]
    rfl
  have hMul : σ.mapMatrix (eulerFallingConnection G n) * V = x ^ n • V.map (derivative^[n]) := by
    rw [restrict_translateToGaussPoint_eulerFallingConnection ht hs]
    exact localEulerFallingConnection_mul t _ V hEq n
  have h := congrArg e.mapMatrix hMul
  change e.mapMatrix (σ.mapMatrix (eulerFallingConnection G n) * V) =
    e.mapMatrix (x ^ n • V.map (derivative^[n])) at h
  rw [map_mul, hV₀, mul_one] at h
  have hEntry := congrArg (fun M : Matrix (Fin d) (Fin d) E => M i j) h
  change e (σ (eulerFallingConnection G n i j)) = e (x ^ n * (derivative^[n]) (V i j)) at hEntry
  rw [hEvalσ, map_mul, map_pow, hx, ← factorial_smul_hasseDerivative, Algebra.smul_def, map_mul] at hEntry
  have hScalar (b : E) : e (algebraMap E (TateDisk E s) b) = b := by
    rw [← constantCoeff_taylor, taylor_algebraMap, PowerSeries.constantCoeff_C]
  have hh : taylor s (V i j) = Y i j :=
    congrArg (fun M : Matrix (Fin d) (Fin d) E⟦X⟧ => M i j) hV
  rw [hScalar, evalAtZero_hasseDerivative, hh] at hEntry
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), hEntry]
  ring

end EValuesFactorization.TateDisk
