import WideE.Laurent
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring

/-! A degree argument for differential elimination of distinct exponential phases. -/

namespace EValuesFactorization

open LaurentPolynomial

private theorem polynomialElimination_ne_zero {K : Type*} [Field K]
    {p q : Polynomial K} {α β : K} (hp : p ≠ 0) (hq : q ≠ 0) (hαβ : α ≠ β) :
    p * (q.derivative + Polynomial.C β * q) -
      (p.derivative + Polynomial.C α * p) * q ≠ 0 := by
  intro h
  have heq : p * q.derivative - p.derivative * q = Polynomial.C (α - β) * (p * q) := by
    calc
      _ = (p * (q.derivative + Polynomial.C β * q) -
          (p.derivative + Polynomial.C α * p) * q) + Polynomial.C (α - β) * (p * q) := by
            rw [map_sub]
            ring
      _ = _ := by rw [h, zero_add]
  have hlt₁ : (p * q.derivative).degree < (p * q).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul]
    exact WithBot.add_lt_add_left (fun h => hp (Polynomial.degree_eq_bot.mp h))
      (Polynomial.degree_derivative_lt hq)
  have hlt₂ : (p.derivative * q).degree < (p * q).degree := by
    rw [Polynomial.degree_mul, Polynomial.degree_mul]
    exact WithBot.add_lt_add_right (fun h => hq (Polynomial.degree_eq_bot.mp h))
      (Polynomial.degree_derivative_lt hp)
  have hlt := (Polynomial.degree_sub_le _ _).trans_lt (max_lt hlt₁ hlt₂)
  change (p * q.derivative - p.derivative * q).degree < (p * q).degree at hlt
  rw [heq, Polynomial.degree_C_mul (sub_ne_zero.mpr hαβ)] at hlt
  exact (lt_irrefl _) hlt

private noncomputable def elimination {K : Type*} [Field K] (p q : LaurentPolynomial K) (α β : K) :
    LaurentPolynomial K :=
  p * (WideE.laurentDerivation q + C β * q) - (WideE.laurentDerivation p + C α * p) * q

private theorem elimination_mul {K : Type*} [Field K] (p q u : LaurentPolynomial K)
    (α β : K) : elimination (p * u) (q * u) α β = elimination p q α β * u ^ 2 := by
  simp only [elimination, Derivation.leibniz, smul_eq_mul]
  ring

/-- The coefficient left by differential elimination is nonzero when both input
coefficients are nonzero and the two phases are distinct. -/
theorem exponentialEliminationCoefficient_ne_zero {K : Type*} [Field K]
    {p q : LaurentPolynomial K} {α β : K} (hp : p ≠ 0) (hq : q ≠ 0) (hαβ : α ≠ β) :
    p * (WideE.laurentDerivation q + C β * q) -
      (WideE.laurentDerivation p + C α * p) * q ≠ 0 := by
  intro h
  change elimination p q α β = 0 at h
  obtain ⟨m, P, hP⟩ := p.exists_T_pow
  obtain ⟨n, Q, hQ⟩ := q.exists_T_pow
  let u : LaurentPolynomial K := T ((m + n : ℕ) : ℤ)
  have hu : u ≠ 0 := (isUnit_T _).ne_zero
  have hPm : p * u = (P * Polynomial.X ^ n).toLaurent := by
    simp only [u, Nat.cast_add]
    rw [← mul_T_assoc, ← hP, map_mul, Polynomial.toLaurent_X_pow]
  have hQn : q * u = (Q * Polynomial.X ^ m).toLaurent := by
    simp only [u, Nat.cast_add]
    rw [add_comm (m : ℤ) (n : ℤ), ← mul_T_assoc, ← hQ,
      map_mul, Polynomial.toLaurent_X_pow]
  have hscaled : elimination (p * u) (q * u) α β = 0 := by
    rw [elimination_mul, h, zero_mul]
  have hPne : P * Polynomial.X ^ n ≠ 0 := fun hzero =>
    mul_ne_zero hp hu (by rw [hPm, hzero, map_zero])
  have hQne : Q * Polynomial.X ^ m ≠ 0 := fun hzero =>
    mul_ne_zero hq hu (by rw [hQn, hzero, map_zero])
  rw [hPm, hQn] at hscaled
  simp only [elimination, WideE.laurentDerivation_toLaurent] at hscaled
  apply polynomialElimination_ne_zero hPne hQne hαβ
  apply Polynomial.toLaurent_injective
  simpa only [Polynomial.toLaurent_C, map_add, map_mul, map_sub, map_zero] using hscaled

end EValuesFactorization
