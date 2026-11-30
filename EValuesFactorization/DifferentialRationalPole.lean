import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-! Simple-pole obstruction over a differential coefficient field. -/

namespace EValuesFactorization

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (δ : Derivation k K K) (D : Derivation k (RatFunc K) (RatFunc K))
variable (hD : ∀ a : K, D (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) (δ a))
variable (hX : D (RatFunc.X : RatFunc K) = 1)

include hD hX

private theorem rationalDerivation_preserves_polynomials (p : Polynomial K) :
    ∃ r : Polynomial K, D (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) r := by
  let e := algebraMap (Polynomial K) (RatFunc K)
  have hC (a : K) : e (C a) = algebraMap K (RatFunc K) a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) a).symm
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨C (δ a), ?_⟩
    change D (e (C a)) = e (C (δ a))
    rw [hC, hD, hC]
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by rw [map_add, map_add, hr, hs, map_add]⟩
  | monomial n a ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨C a * X ^ n + X * r, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul,
      RatFunc.algebraMap_X, hX, hr, mul_one, map_add]
    simp only [map_mul, RatFunc.algebraMap_X]

omit hD in
private theorem rationalDerivation_X_mul_pow (n : ℕ) :
    (RatFunc.X : RatFunc K) * D (RatFunc.X ^ n) = (n : RatFunc K) * RatFunc.X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow, hX, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.succ_sub_one, pow_succ]
    ring

variable [CharZero K]

/-- An ordinary simple pole with nonzero coefficient has no rational antiderivative.
The coefficient is independent of `z`, but its own derivative in `K` may be nonzero. -/
theorem rationalDerivation_ne_coefficient_div_X {c : K} (hc : c ≠ 0) (a : RatFunc K) :
    D a ≠ algebraMap K (RatFunc K) c / RatFunc.X := by
  intro ha
  let p := a.num
  let q := a.denom
  let j := q.rootMultiplicity 0
  let e := algebraMap (Polynomial K) (RatFunc K)
  let x : RatFunc K := RatFunc.X
  have hq : q ≠ 0 := RatFunc.denom_ne_zero a
  obtain ⟨r, hqr, hr⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq (0 : K)
  have hfactor : q = X ^ j * r := by simpa [j] using hqr
  have hr0 : r.eval 0 ≠ 0 := by
    intro h
    apply hr
    simp only [map_zero, sub_zero, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, h]
  have hpq : a * (x ^ j * e r) = e p := by
    have h := RatFunc.num_div_denom a
    have hq' : e q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have hprod := (div_eq_iff hq').mp h
    change e p = a * e q at hprod
    rw [hfactor, map_mul, map_pow, RatFunc.algebraMap_X] at hprod
    exact hprod.symm
  obtain ⟨dp, hdp⟩ := rationalDerivation_preserves_polynomials δ D hD hX p
  obtain ⟨dr, hdr⟩ := rationalDerivation_preserves_polynomials δ D hD hX r
  change D (e p) = e dp at hdp
  change D (e r) = e dr at hdr
  have heq := congrArg D hpq
  change D (a * (x ^ j * e r)) = D (e p) at heq
  have hDprod : a * (x ^ j * e dr + e r * D (x ^ j)) + x ^ j * e r * D a = e dp := by
    simpa only [D.leibniz, smul_eq_mul, hdp, hdr] using heq
  have hpw : x * D (x ^ j) = (j : RatFunc K) * x ^ j := rationalDerivation_X_mul_pow D hX j
  have hC (d : K) : e (C d) = algebraMap K (RatFunc K) d :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) d).symm
  have hca : x * D a = e (C c) := by
    change (RatFunc.X : RatFunc K) * D a = _
    rw [ha, mul_comm (RatFunc.X : RatFunc K), div_mul_cancel₀ _ RatFunc.X_ne_zero, hC]
  have hpoly :
      C c * X ^ j * r ^ 2 + C (j : K) * p * r + X * p * dr = X * r * dp := by
    apply RatFunc.algebraMap_injective K
    change e _ = e _
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, hC (j : K), map_natCast]
    change e (C c) * x ^ j * (e r) ^ 2 + (j : RatFunc K) * e p * e r +
        x * e p * e dr = x * e r * e dp
    linear_combination x * e r * hDprod - a * (e r) ^ 2 * hpw -
      x ^ j * (e r) ^ 2 * hca - ((j : RatFunc K) * e r + x * e dr) * hpq
  have hev := congrArg (Polynomial.eval (0 : K)) hpoly
  have hzero : c * 0 ^ j * (r.eval 0) ^ 2 + (j : K) * p.eval 0 * r.eval 0 = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, zero_mul, add_zero] using hev
  by_cases hj : j = 0
  · have h : c * (r.eval 0) ^ 2 = 0 := by simpa [hj] using hzero
    exact mul_ne_zero hc (pow_ne_zero _ hr0) h
  · have hqx : (X : Polynomial K) ∣ q := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hfactor]
      simp [zero_pow hj]
    have hp0 : p.eval 0 ≠ 0 := by
      intro h
      have hpx : (X : Polynomial K) ∣ p := by
        rwa [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.not_isUnit_X ((RatFunc.isCoprime_num_denom a).isUnit_of_dvd' hpx hqx)
    have h : (j : K) * p.eval 0 * r.eval 0 = 0 := by simpa [zero_pow hj] using hzero
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hj) hp0) hr0 h

end EValuesFactorization
