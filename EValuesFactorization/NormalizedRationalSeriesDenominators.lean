import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic.Ring

/-! Fixed rational scalar factors have exponential coefficient denominators. -/

noncomputable section

open Finset
open scoped PowerSeries Polynomial

namespace EValuesFactorization

variable {K : Type*} [Field K]

/-- In a normalized rational equation, a fixed integer clearing the two
polynomials gives an exponential clearing of every coefficient prefix. -/
theorem isIntegral_coeff_of_normalizedRationalSeries
    (P Q : K[X]) (hQ₀ : Q.coeff 0 = 1) (f : K⟦X⟧) (hf : (Q : K⟦X⟧) * f = P)
    (D : ℕ) (hP : ∀ n, IsIntegral ℤ ((D : K) * P.coeff n))
    (hQ : ∀ n, IsIntegral ℤ ((D : K) * Q.coeff n)) :
    ∀ n, IsIntegral ℤ ((D : K) ^ (n + 1) * PowerSeries.coeff K n f) := by
  have hD : IsIntegral ℤ (D : K) := by
    simpa only [map_natCast] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (D : ℤ)))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let b (u : ℕ × ℕ) := Q.coeff u.1 * PowerSeries.coeff K u.2 f
    let s := (antidiagonal n).erase (0, n)
    have hCoeff : ∑ u ∈ antidiagonal n, b u = P.coeff n := by
      have h := congrArg (PowerSeries.coeff K n) hf
      simpa only [PowerSeries.coeff_mul, Polynomial.coeff_coe, b] using h
    have hKey : (0, n) ∈ antidiagonal n := mem_antidiagonal.mpr (zero_add n)
    have hLead : b (0, n) = PowerSeries.coeff K n f := by simp [b, hQ₀]
    rw [← sum_erase_add (antidiagonal n) b hKey, hLead] at hCoeff
    rw [show PowerSeries.coeff K n f = P.coeff n - ∑ u ∈ s, b u from eq_sub_of_add_eq' hCoeff,
      mul_sub, mul_sum]
    refine IsIntegral.sub ?_ (IsIntegral.sum _ ?_)
    · rw [pow_succ, mul_assoc]
      exact (hD.pow n).mul (hP n)
    · intro u hu
      have hNot : u ≠ (0, n) := (mem_erase.mp hu).1
      have hIndex : u.1 + u.2 = n := mem_antidiagonal.mp (mem_erase.mp hu).2
      have hu₁ : 0 < u.1 := by
        by_contra! h
        exact hNot (Prod.ext (by omega) (by omega))
      have hu₂ : u.2 < n := by omega
      have hPow₁ : (D : K) ^ u.1 = (D : K) ^ (u.1 - 1) * (D : K) := by
        rw [← pow_succ, Nat.sub_add_cancel hu₁]
      have hPow : n + 1 = u.1 + (u.2 + 1) := by omega
      have hInt : IsIntegral ℤ ((D : K) ^ u.1 * Q.coeff u.1) := by
        rw [hPow₁, mul_assoc]
        exact (hD.pow _).mul (hQ u.1)
      convert hInt.mul (ih u.2 hu₂) using 1
      rw [hPow, pow_add]
      dsimp only [b]
      ring

/-- A positive integer clears a finite family of number-field scalars. -/
theorem exists_positive_integral_multiplier_finset [NumberField K] (s : Finset K) :
    ∃ D : ℕ, 0 < D ∧ ∀ a ∈ s, IsIntegral ℤ ((D : K) * a) := by
  obtain ⟨c, hc, hIntegral⟩ := exists_integral_multiples ℤ ℚ s
  let D := c.natAbs ^ 2
  have hD : 0 < D := pow_pos (Int.natAbs_pos.mpr hc) _
  have hCast : (D : K) = (c : K) ^ 2 := by
    change ((c.natAbs ^ 2 : ℕ) : K) = (c : K) ^ 2
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
      congrArg (fun z : ℤ => (z : K)) (Int.natAbs_sq c)
  have hcInt : IsIntegral ℤ (c : K) := isIntegral_algebraMap
  refine ⟨D, hD, fun a ha => ?_⟩
  rw [hCast, pow_two, mul_assoc]
  exact hcInt.mul (by simpa only [Algebra.smul_def] using hIntegral a ha)

/-- Over a number field, two fixed polynomials in a normalized rational
equation give one exponential clearing of the power-series coefficients. -/
theorem exists_denominator_of_normalizedRationalSeries [NumberField K]
    (P Q : K[X]) (hQ₀ : Q.coeff 0 = 1) (f : K⟦X⟧) (hf : (Q : K⟦X⟧) * f = P) :
    ∃ D : ℕ, 0 < D ∧ ∀ n m : ℕ, m ≤ n →
      IsIntegral ℤ ((D : K) ^ (n + 1) * PowerSeries.coeff K m f) := by
  classical
  let s := (P.support.image P.coeff) ∪ (Q.support.image Q.coeff)
  obtain ⟨D, hD, hClear⟩ := exists_positive_integral_multiplier_finset s
  have hP (n : ℕ) : IsIntegral ℤ ((D : K) * P.coeff n) := by
    by_cases h : n ∈ P.support
    · exact hClear _ (mem_union_left _ (mem_image_of_mem _ h))
    · rw [Polynomial.not_mem_support_iff.mp h, mul_zero]
      exact isIntegral_zero
  have hQ (n : ℕ) : IsIntegral ℤ ((D : K) * Q.coeff n) := by
    by_cases h : n ∈ Q.support
    · exact hClear _ (mem_union_right _ (mem_image_of_mem _ h))
    · rw [Polynomial.not_mem_support_iff.mp h, mul_zero]
      exact isIntegral_zero
  have hAll := isIntegral_coeff_of_normalizedRationalSeries P Q hQ₀ f hf D hP hQ
  have hDInt : IsIntegral ℤ (D : K) := by
    simpa only [map_natCast] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (D : ℤ)))
  refine ⟨D, hD, fun n m hm => ?_⟩
  rw [show n + 1 = (n - m) + (m + 1) by omega, pow_add, mul_assoc]
  exact (hDInt.pow _).mul (hAll m)

end EValuesFactorization
