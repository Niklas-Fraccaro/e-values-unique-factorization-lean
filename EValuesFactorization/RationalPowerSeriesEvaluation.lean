import EValuesFactorization.GenericRationalTaylor
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Rational evaluation at a power series whose constant is a Gauss point. -/

noncomputable section

open Polynomial
open scoped PowerSeries NNReal

namespace EValuesFactorization

variable {K E : Type*} [NormedField K] [NontriviallyNormedField E] [Algebra K E]

/-- Polynomial evaluation at a formal power-series coordinate. -/
def evalPolynomialAtPowerSeries (g : E⟦X⟧) : K[X] →+* E⟦X⟧ :=
  Polynomial.eval₂RingHom ((PowerSeries.C E).comp (algebraMap K E)) g

@[simp] theorem evalPolynomialAtPowerSeries_X (g : E⟦X⟧) :
    evalPolynomialAtPowerSeries (K := K) g X = g := by
  simp [evalPolynomialAtPowerSeries]

@[simp] theorem evalPolynomialAtPowerSeries_C (g : E⟦X⟧) (c : K) :
    evalPolynomialAtPowerSeries g (Polynomial.C c) = PowerSeries.C E (algebraMap K E c) := by
  simp [evalPolynomialAtPowerSeries]

private theorem evalPolynomialAtPowerSeries_isUnit {g : E⟦X⟧}
    (hg : IsGaussPoint (K := K) 1 (PowerSeries.constantCoeff E g))
    (P : nonZeroDivisors K[X]) : IsUnit (evalPolynomialAtPowerSeries g P.val) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hEval : P.val.eval₂ (algebraMap K E) (PowerSeries.constantCoeff E g) = 0 := by
    change PowerSeries.constantCoeff E
      (P.val.eval₂ ((PowerSeries.C E).comp (algebraMap K E)) g) = 0 at h
    rw [Polynomial.hom_eval₂] at h
    have hC : (PowerSeries.constantCoeff E).comp ((PowerSeries.C E).comp (algebraMap K E)) =
        algebraMap K E := RingHom.ext fun c => PowerSeries.constantCoeff_C _
    rwa [hC] at h
  have hNorm := hg P.val
  rw [hEval, nnnorm_zero] at hNorm
  exact nonZeroDivisors.ne_zero P.property (eq_zero_of_gaussNNNorm_eq_zero zero_lt_one hNorm.symm)

/-- Evaluation at a formal coordinate extends from polynomials to rational
functions when the constant of the coordinate is a unit Gauss point. -/
def evalRationalAtPowerSeries (g : E⟦X⟧)
    (hg : IsGaussPoint (K := K) 1 (PowerSeries.constantCoeff E g)) : RatFunc K →+* E⟦X⟧ :=
  IsLocalization.lift (evalPolynomialAtPowerSeries_isUnit hg)

@[simp] theorem evalRationalAtPowerSeries_algebraMap (g : E⟦X⟧)
    (hg : IsGaussPoint (K := K) 1 (PowerSeries.constantCoeff E g)) (P : K[X]) :
    evalRationalAtPowerSeries g hg (algebraMap K[X] (RatFunc K) P) = evalPolynomialAtPowerSeries g P :=
  IsLocalization.lift_eq (evalPolynomialAtPowerSeries_isUnit hg) P

@[simp] theorem evalRationalAtPowerSeries_X (g : E⟦X⟧)
    (hg : IsGaussPoint (K := K) 1 (PowerSeries.constantCoeff E g)) :
    evalRationalAtPowerSeries g hg RatFunc.X = g := by
  rw [← RatFunc.algebraMap_X, evalRationalAtPowerSeries_algebraMap, evalPolynomialAtPowerSeries_X]

end EValuesFactorization
