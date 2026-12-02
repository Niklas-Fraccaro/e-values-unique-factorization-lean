import EValuesFactorization.FrobeniusLocalCoordinate
import EValuesFactorization.GenericODESolution
import EValuesFactorization.PolynomialSubstitutionDerivative

/-! Pullback of a local Euler equation through a Frobenius power coordinate. -/

noncomputable section

open Polynomial
open scoped PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] [DecidableEq ι]

private theorem formalPolynomialSubstitution_C (P : K[X]) (h₀ : P.coeff 0 = 0) (a : K) :
    formalPolynomialSubstitution P h₀ (PowerSeries.C K a) = PowerSeries.C K a := by
  rw [← Polynomial.coe_C, formalPolynomialSubstitution_coe, Polynomial.C_comp]

private theorem formalPolynomialSubstitution_frobeniusCenter (p : ℕ) (t : K) :
    formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
      (coeff_zero_frobeniusLocalCoordinate p t) (PowerSeries.C K (t ^ p) + PowerSeries.X) =
      (PowerSeries.C K t + PowerSeries.X) ^ p := by
  rw [map_add, formalPolynomialSubstitution_C, formalPolynomialSubstitution_X]
  change PowerSeries.C K (t ^ p) + (((X + C t) ^ p - C (t ^ p) : K[X]) : K⟦X⟧) = _
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  ring

private theorem mul_derivative_frobeniusLocalCoordinate (p : ℕ) (hp : 0 < p) (t : K) :
    (PowerSeries.C K t + PowerSeries.X) * ((frobeniusLocalCoordinate p t).derivative : K⟦X⟧) =
      (p : K) • (PowerSeries.C K t + PowerSeries.X) ^ p := by
  have h : (X + C t) * (frobeniusLocalCoordinate p t).derivative =
      C (p : K) * (X + C t) ^ p := by
    rw [frobeniusLocalCoordinate, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
      add_zero, mul_one]
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp]
  have h' := congrArg (fun Q : K[X] => (Q : K⟦X⟧)) h
  change (((X + C t) * (frobeniusLocalCoordinate p t).derivative : K[X]) : K⟦X⟧) =
    ((C (p : K) * (X + C t) ^ p : K[X]) : K⟦X⟧) at h'
  rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm PowerSeries.X] at h'
  simpa only [Algebra.smul_def, PowerSeries.algebraMap_apply] using h'

/-- Local pullback takes the Euler equation with the cover-degree multiplier
to the Euler equation in the original coordinate. -/
theorem frobeniusLocalSubstitution_eulerEquation (p : ℕ) (hp : 0 < p) (t : K)
    (A Y : Matrix ι ι K⟦X⟧)
    (hY : (p : K) • ((PowerSeries.C K (t ^ p) + PowerSeries.X) • formalMatrixDerivative Y) = A * Y) :
    let χ := formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
      (coeff_zero_frobeniusLocalCoordinate p t)
    (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative (χ.toRingHom.mapMatrix Y) =
      χ.toRingHom.mapMatrix A * χ.toRingHom.mapMatrix Y := by
  let P := frobeniusLocalCoordinate p t
  let χ := formalPolynomialSubstitution P (coeff_zero_frobeniusLocalCoordinate p t)
  let X₀ := PowerSeries.C K t + PowerSeries.X
  let X₁ := PowerSeries.C K (t ^ p) + PowerSeries.X
  let U := χ.toRingHom.mapMatrix (formalMatrixDerivative Y)
  have hD : formalMatrixDerivative (χ.toRingHom.mapMatrix Y) = (P.derivative : K⟦X⟧) • U := by
    apply Matrix.ext
    intro i j
    change PowerSeries.derivative K (χ (Y i j)) =
      (P.derivative : K⟦X⟧) * χ (PowerSeries.derivative K (Y i j))
    rw [derivative_formalPolynomialSubstitution, mul_comm]
  have hMap : χ.toRingHom.mapMatrix ((p : K) • (X₁ • formalMatrixDerivative Y)) =
      (p : K) • (χ X₁ • U) := by
    apply Matrix.ext
    intro i j
    change χ ((p : K) • (X₁ * PowerSeries.derivative K (Y i j))) =
      (p : K) • (χ X₁ * χ (PowerSeries.derivative K (Y i j)))
    rw [map_smul, map_mul]
  have hScaled : X₀ * (P.derivative : K⟦X⟧) = (p : K) • χ X₁ := by
    rw [show χ X₁ = X₀ ^ p from formalPolynomialSubstitution_frobeniusCenter p t]
    exact mul_derivative_frobeniusLocalCoordinate p hp t
  have h := congrArg χ.toRingHom.mapMatrix hY
  change χ.toRingHom.mapMatrix ((p : K) • (X₁ • formalMatrixDerivative Y)) =
    χ.toRingHom.mapMatrix (A * Y) at h
  rw [hMap, map_mul] at h
  change X₀ • formalMatrixDerivative (χ.toRingHom.mapMatrix Y) = _
  rw [hD, smul_smul, hScaled, smul_assoc]
  exact h

end EValuesFactorization
