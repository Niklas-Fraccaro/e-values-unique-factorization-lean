import EValuesFactorization.TatePolynomialTaylorSubstitution
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The derivative of a formal power series after a polynomial substitution. -/

noncomputable section

open Polynomial
open scoped PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K]

private theorem derivative_X_pow_dvd (n : ℕ) {f : K⟦X⟧}
    (h : PowerSeries.X ^ (n + 1) ∣ f) : PowerSeries.X ^ n ∣ PowerSeries.derivative K f := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.mp h (i + 1) (Nat.succ_lt_succ hi),
    zero_mul]

/-- Formal substitution by a polynomial with zero constant term satisfies
the usual chain rule. -/
theorem derivative_formalPolynomialSubstitution (P : K[X]) (h₀ : P.coeff 0 = 0)
    (f : K⟦X⟧) :
    PowerSeries.derivative K (formalPolynomialSubstitution P h₀ f) =
      formalPolynomialSubstitution P h₀ (PowerSeries.derivative K f) * (P.derivative : K[X]) := by
  let χ := formalPolynomialSubstitution P h₀
  let d := PowerSeries.derivative K
  have hP₀ : PowerSeries.X ∣ (P : K⟦X⟧) := by
    rw [← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.X_pow_dvd_iff]
    intro i hi
    have h : i = 0 := Nat.lt_one_iff.mp hi
    simpa only [h, Polynomial.coeff_coe] using h₀
  have hPreserves (n : ℕ) {F : K⟦X⟧} (h : PowerSeries.X ^ n ∣ F) :
      PowerSeries.X ^ n ∣ χ F := by
    have hχ := map_dvd χ h
    change χ (PowerSeries.X ^ n) ∣ χ F at hχ
    rw [map_pow, show χ PowerSeries.X = (P : K⟦X⟧) from formalPolynomialSubstitution_X P h₀] at hχ
    exact (pow_dvd_pow_of_dvd hP₀ n).trans hχ
  apply PowerSeries.ext
  intro n
  let Q := PowerSeries.trunc (n + 2) f
  let g : K⟦X⟧ := Q
  have hTail : PowerSeries.X ^ (n + 2) ∣ f - g := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    change PowerSeries.coeff K j (f - (Q : K⟦X⟧)) = 0
    rw [map_sub, Polynomial.coeff_coe]
    change PowerSeries.coeff K j f - (PowerSeries.trunc (n + 2) f).coeff j = 0
    rw [PowerSeries.coeff_trunc, if_pos hj, sub_self]
  have hLeft : PowerSeries.coeff K n (d (χ f)) = PowerSeries.coeff K n (d (χ g)) := by
    have hDvd := derivative_X_pow_dvd (n + 1) (hPreserves (n + 2) hTail)
    have h := PowerSeries.X_pow_dvd_iff.mp hDvd n (Nat.lt_succ_self n)
    simpa only [map_sub, sub_eq_zero, d] using h
  have hRight :
      PowerSeries.coeff K n (χ (d f) * (P.derivative : K[X])) =
        PowerSeries.coeff K n (χ (d g) * (P.derivative : K[X])) := by
    have hDvd := (hPreserves (n + 1) (derivative_X_pow_dvd (n + 1) hTail)).trans
      (dvd_mul_right (χ (d (f - g))) (P.derivative : K⟦X⟧))
    have h := PowerSeries.X_pow_dvd_iff.mp hDvd n (Nat.lt_succ_self n)
    simpa only [d, map_sub, sub_mul, sub_eq_zero] using h
  have hPoly : d (χ g) = χ (d g) * (P.derivative : K[X]) := by
    change PowerSeries.derivative K (formalPolynomialSubstitution P h₀ (Q : K⟦X⟧)) =
      formalPolynomialSubstitution P h₀ (PowerSeries.derivative K (Q : K⟦X⟧)) * (P.derivative : K[X])
    rw [formalPolynomialSubstitution_coe, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
      formalPolynomialSubstitution_coe, Polynomial.derivative_comp, Polynomial.coe_mul]
    exact mul_comm _ _
  exact hLeft.trans ((congrArg (PowerSeries.coeff K n) hPoly).trans hRight.symm)

end EValuesFactorization
