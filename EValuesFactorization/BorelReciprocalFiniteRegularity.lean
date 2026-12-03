import ReciprocalGaugeCoefficients
import Mathlib.Algebra.Polynomial.RingDivision

/-! Inverting the Borel coordinate preserves finite nonzero root orders
in the exact gauged source of the selected Fourier operator. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

private theorem reflect_degree_le {p : K[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    (p.reflect d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reflect, revAt_eq_self_of_lt hj]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hj)

private theorem reflect_X_sub_C_pow (a : K) (ha : a ≠ 0) (l : ℕ) :
    reflect l ((X - C a) ^ l) = C ((-a) ^ l) * (X - C a⁻¹) ^ l := by
  have hBase : reflect 1 (X - C a) = C (-a) * (X - C a⁻¹) := by
    rw [reflect_sub, reflect_one_X, reflect_C, pow_one, mul_sub, ← C_mul, neg_mul,
      mul_inv_cancel₀ ha, C_neg, C_neg, C_1]
    ring
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show (X - C a) ^ (l + 1) = (X - C a) ^ l * (X - C a) by exact pow_succ _ _,
      reflect_mul (F := l) (G := 1) _ _ (by simp [natDegree_pow, natDegree_X_sub_C])
        (by simp [natDegree_X_sub_C]), ih, hBase, pow_succ, C_mul, pow_succ]
    ring

private theorem reflect_X_sub_C_pow_dvd (a : K) (ha : a ≠ 0) {p : K[X]} {d l : ℕ}
    (hDegree : p.natDegree ≤ d) (hp : (X - C a) ^ l ∣ p) :
    (X - C a⁻¹) ^ l ∣ p.reflect d := by
  by_cases hp₀ : p = 0
  · simp [hp₀]
  obtain ⟨q, hq⟩ := hp
  have hq₀ : q ≠ 0 := fun h => hp₀ (by simp [hq, h])
  have hProduct : l + q.natDegree ≤ d := by
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq₀,
      natDegree_pow, natDegree_X_sub_C, mul_one] at hDegree
    exact hDegree
  have hqDegree : q.natDegree ≤ d - l := by omega
  have hD : l + (d - l) = d := by omega
  refine ⟨C ((-a) ^ l) * q.reflect (d - l), ?_⟩
  have hReflect : reflect (l + (d - l)) ((X - C a) ^ l * q) =
      reflect l ((X - C a) ^ l) * q.reflect (d - l) :=
    reflect_mul _ _ (by simp [natDegree_pow, natDegree_X_sub_C]) hqDegree
  rw [hq, ← hD, hReflect, reflect_X_sub_C_pow a ha]
  rw [hD]
  ring

/-- At a nonzero point, the multiplicity after the fixed-degree reciprocal
change equals the multiplicity at the inverse point of the same polynomial. -/
theorem rootMultiplicity_reflect_of_ne_zero (a : K) (ha : a ≠ 0) (p : K[X]) (d : ℕ)
    (hDegree : p.natDegree ≤ d) : (p.reflect d).rootMultiplicity a = p.rootMultiplicity a⁻¹ := by
  by_cases hp : p = 0
  · simp [hp, rootMultiplicity_zero]
  have hp' : p.reflect d ≠ 0 := fun h => hp (reflect_eq_zero_iff.mp h)
  have hpp : (p.reflect d).reflect d = p := by
    ext i
    simp only [coeff_reflect, revAt_invol]
  apply le_antisymm
  · rw [le_rootMultiplicity_iff hp]
    have h := reflect_X_sub_C_pow_dvd a ha (reflect_degree_le hDegree) (pow_rootMultiplicity_dvd (p.reflect d) a)
    rwa [hpp] at h
  · rw [le_rootMultiplicity_iff hp']
    have h := reflect_X_sub_C_pow_dvd a⁻¹ (inv_ne_zero ha) hDegree (pow_rootMultiplicity_dvd p a⁻¹)
    rwa [inv_inv] at h

set_option maxHeartbeats 1300000 in
/-- The first possibly nonzero coefficient at a nonzero reciprocal point
is scaled by the linear term of the reciprocal change and the fixed
polynomial clearing. This also applies when that coefficient vanishes. -/
theorem coeff_reflect_atFinitePoint_of_pow_dvd (a : K) (ha : a ≠ 0) (p : K[X]) (d l : ℕ)
    (hDegree : p.natDegree ≤ d) (hp : (X - C a⁻¹) ^ l ∣ p) :
    ((p.reflect d).comp (X + C a)).coeff l =
      a ^ d * (-(a⁻¹ ^ 2)) ^ l * (p.comp (X + C a⁻¹)).coeff l := by
  by_cases hp₀ : p = 0
  · simp [hp₀]
  obtain ⟨q, hq⟩ := hp
  have hq₀ : q ≠ 0 := fun h => hp₀ (by simp [hq, h])
  have hProduct : l + q.natDegree ≤ d := by
    rw [hq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a⁻¹)) hq₀,
      natDegree_pow, natDegree_X_sub_C, mul_one] at hDegree
    exact hDegree
  have hqDegree : q.natDegree ≤ d - l := by omega
  have hD : l + (d - l) = d := by omega
  have hPower (b : K) (v : K[X]) : (((X - C b) ^ l * v).comp (X + C b)).coeff l = v.eval b := by
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    calc
      _ = (v.comp (X + C b)).coeff 0 := by
        simpa only [zero_add] using coeff_X_pow_mul (v.comp (X + C b)) l 0
      _ = _ := by rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have hReflect : p.reflect d = C ((-a⁻¹) ^ l) * (X - C a) ^ l * q.reflect (d - l) := by
    have h := reflect_mul ((X - C a⁻¹) ^ l) q (F := l) (G := d - l)
      (by simp [natDegree_pow, natDegree_X_sub_C]) hqDegree
    rw [hD, ← hq, reflect_X_sub_C_pow a⁻¹ (inv_ne_zero ha), inv_inv] at h
    exact h
  have hReflectedCoeff : ((p.reflect d).comp (X + C a)).coeff l = ((-a⁻¹) ^ l) * (q.reflect (d - l)).eval a := by
    rw [hReflect, mul_assoc, mul_comp, C_comp, coeff_C_mul, hPower]
  letI : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
  have hReflectedEval : (q.reflect (d - l)).eval a = a ^ (d - l) * q.eval a⁻¹ := by
    have h := eval₂_reflect_mul_pow (RingHom.id K) a⁻¹ (d - l) q hqDegree
    change (q.reflect (d - l)).eval (⅟ a⁻¹) * (a⁻¹) ^ (d - l) = q.eval a⁻¹ at h
    rw [invOf_eq_inv, inv_inv] at h
    apply (mul_left_cancel₀ (pow_ne_zero (d - l) (inv_ne_zero ha)))
    rw [mul_comm _ ((q.reflect (d - l)).eval a), h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha,
      one_pow, one_mul]
  rw [hReflectedCoeff, hReflectedEval, hq, hPower]
  have hPow : a ^ d = a ^ (d - l) * a ^ l := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hNeg : (-a⁻¹) ^ l = (-1 : K) ^ l * (a⁻¹) ^ l := by rw [← mul_pow, neg_one_mul]
  have hNegSq : (-(a⁻¹ ^ 2)) ^ l = (-1 : K) ^ l * (a⁻¹) ^ l * (a⁻¹) ^ l := by
    rw [pow_two, ← neg_one_mul (a⁻¹ * a⁻¹), mul_pow, mul_pow, mul_assoc]
  rw [hPow, hNeg, hNegSq]
  simp only [inv_pow]
  field_simp [pow_ne_zero l ha]
  ring

set_option maxHeartbeats 1300000 in
/-- The literal reciprocal source for the selected Fourier operator is
regular at a nonzero center whenever the original source is regular at
the inverse center. The reciprocal gauge uses the original coefficients. -/
theorem reciprocalSource_regularAtNonzeroFinitePoint (a : K) (ha : a ≠ 0) (r : ℕ)
    (q : Fin (r + 1) → K[X]) (hq : q (Fin.last r) ≠ 0)
    (hRegular : ∀ i, q i ≠ 0 →
      (q (Fin.last r)).rootMultiplicity a⁻¹ + i.val ≤ (q i).rootMultiplicity a⁻¹ + r) :
    let d := reciprocalCommonDegree r q
    ∀ j : Fin (r + 1), reciprocalSourcePolynomial r d q j.val ≠ 0 →
      (reciprocalSourcePolynomial r d q r).rootMultiplicity a + j.val ≤
        (reciprocalSourcePolynomial r d q j.val).rootMultiplicity a + r := by
  classical
  let d := reciprocalCommonDegree r q
  let m := (q (Fin.last r)).rootMultiplicity a⁻¹
  have hTop : (reciprocalSourcePolynomial r d q r).rootMultiplicity a = m := by
    have hMonomial : (Polynomial.C ((-1 : K) ^ r) * X ^ (2 * r + 1)).eval a ≠ 0 := by
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ ha)
    have hMultMonomial : (Polynomial.C ((-1 : K) ^ r) * X ^ (2 * r + 1)).rootMultiplicity a = 0 :=
      rootMultiplicity_eq_zero hMonomial
    have hProduct : reflect d (q (Fin.last r)) * (C ((-1 : K) ^ r) * X ^ (2 * r + 1)) ≠ 0 := by
      rw [← reciprocalSourcePolynomial_top]
      exact reciprocalSourcePolynomial_top_ne_zero r d q hq
    rw [reciprocalSourcePolynomial_top,
      rootMultiplicity_mul hProduct, hMultMonomial, add_zero,
      rootMultiplicity_reflect_of_ne_zero a ha _ d (reciprocalCommonDegree_bound r q (Fin.last r))]
  change ∀ j : Fin (r + 1), reciprocalSourcePolynomial r d q j.val ≠ 0 →
    (reciprocalSourcePolynomial r d q r).rootMultiplicity a + j.val ≤
      (reciprocalSourcePolynomial r d q j.val).rootMultiplicity a + r
  intro j hj
  have hDvd : (X - C a) ^ (m + j.val - r) ∣ reciprocalSourcePolynomial r d q j.val := by
    unfold reciprocalSourcePolynomial
    apply Finset.dvd_sum
    intro i _
    by_cases hij : i.val < j.val
    · rw [reciprocalGaugeCoefficient_above _ _ hij, mul_zero]
      exact dvd_zero _
    by_cases hi : q i = 0
    · rw [hi, reflect_zero, zero_mul]
      exact dvd_zero _
    have hReflection : (q i).reflect d ≠ 0 := (reflect_eq_zero_iff.not.mpr hi)
    have hOrder : m + j.val - r ≤ ((q i).reflect d).rootMultiplicity a := by
      rw [rootMultiplicity_reflect_of_ne_zero a ha _ d (reciprocalCommonDegree_bound r q i)]
      have h := hRegular i hi
      dsimp only [m]
      omega
    exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff hReflection).mp hOrder) _
  have h := (le_rootMultiplicity_iff hj).mpr hDvd
  rw [hTop]
  omega

private theorem coeff_mul_at_X_pow_dvd (P Q : K[X]) (l : ℕ) (h : (X : K[X]) ^ l ∣ P) :
    (P * Q).coeff l = P.coeff l * Q.coeff 0 := by
  obtain ⟨v, rfl⟩ := h
  rw [mul_assoc]
  have h₀ (s : K[X]) : (X ^ l * s).coeff l = s.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul s l 0
  rw [h₀, h₀]
  simp only [coeff_zero_eq_eval_zero, eval_mul]

set_option maxHeartbeats 1300000 in
/-- The literal first Euler face of the gauged reciprocal source differs
from the original face by one common nonzero scalar. The higher source
derivatives cannot affect the face at a nonzero center. -/
theorem reciprocalSource_initialFace_coeff (a : K) (ha : a ≠ 0) (r : ℕ)
    (q : Fin (r + 1) → K[X])
    (hRegular : ∀ i, q i ≠ 0 →
      (q (Fin.last r)).rootMultiplicity a⁻¹ + i.val ≤ (q i).rootMultiplicity a⁻¹ + r)
    (j : Fin (r + 1)) (hGuard : r ≤ (q (Fin.last r)).rootMultiplicity a⁻¹ + j.val) :
    let d := reciprocalCommonDegree r q
    let m := (q (Fin.last r)).rootMultiplicity a⁻¹
    let l := m + j.val - r
    ((reciprocalSourcePolynomial r d q j.val).comp (X + C a)).coeff l =
      (a ^ (d + 1) * (-(a⁻¹ ^ 2)) ^ ((m : ℤ) - r)) * ((q j).comp (X + C a⁻¹)).coeff l := by
  classical
  let d := reciprocalCommonDegree r q
  let m := (q (Fin.last r)).rootMultiplicity a⁻¹
  let l := m + j.val - r
  let u := -(a⁻¹ ^ 2)
  let v := -(a ^ 2)
  change ((reciprocalSourcePolynomial r d q j.val).comp (X + C a)).coeff l =
    (a ^ (d + 1) * u ^ ((m : ℤ) - r)) * ((q j).comp (X + C a⁻¹)).coeff l
  have hDvd (i : Fin (r + 1)) (s : ℕ) (h : s + r ≤ m + i.val) :
      (X - C a⁻¹) ^ s ∣ q i := by
    by_cases hi : q i = 0
    · rw [hi]; exact dvd_zero _
    apply (le_rootMultiplicity_iff hi).mp
    have hOrder := hRegular i hi
    dsimp only [m] at h
    omega
  have hDvd' (i : Fin (r + 1)) (s : ℕ) (h : s + r ≤ m + i.val) :
      (X - C a) ^ s ∣ (q i).reflect d := by
    have hh := reflect_X_sub_C_pow_dvd a⁻¹ (inv_ne_zero ha) (reciprocalCommonDegree_bound r q i) (hDvd i s h)
    rwa [inv_inv] at hh
  have hl : l + r = m + j.val := by dsimp only [l, m]; omega
  have hu : u ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ha))
  have hv : v = u⁻¹ := by
    apply (mul_left_cancel₀ hu)
    rw [mul_inv_cancel₀ hu]
    dsimp only [u, v]
    rw [neg_mul_neg, ← mul_pow, inv_mul_cancel₀ ha, one_pow]
  have hRatio : u ^ l * v ^ j.val = u ^ ((m : ℤ) - r) := by
    have hDiff : (l : ℤ) - j.val = (m : ℤ) - r := by omega
    rw [← hDiff, zpow_natCast_sub_natCast₀ hu, hv, inv_pow, div_eq_mul_inv]
  rw [reciprocalSourcePolynomial, Polynomial.sum_comp, finset_sum_coeff, Finset.sum_eq_single j]
  · rw [mul_comp, coeff_mul_at_X_pow_dvd _ _ l (X_sub_C_pow_dvd_iff.mp (hDvd' j l hl.le)),
      coeff_reflect_atFinitePoint_of_pow_dvd a ha (q j) d l (reciprocalCommonDegree_bound r q j)
        (hDvd j l hl.le),
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      reciprocalGaugeCoefficient_diagonal, eval_mul, eval_C, eval_pow, eval_X]
    have hGauge : (-1 : K) ^ j.val * a ^ (2 * j.val + 1) = v ^ j.val * a := by
      rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow, neg_one_mul]
    rw [hGauge]
    change (a ^ d * u ^ l * ((q j).comp (X + C a⁻¹)).coeff l) * (v ^ j.val * a) = _
    rw [← hRatio, pow_succ]
    ring
  · intro i _ hij
    by_cases h : i.val < j.val
    · rw [reciprocalGaugeCoefficient_above _ _ h, mul_zero, zero_comp, coeff_zero]
    have hlt : j.val < i.val := lt_of_le_of_ne (le_of_not_gt h) (fun he => hij (Fin.ext he.symm))
    apply Polynomial.X_pow_dvd_iff.mp _ l (Nat.lt_succ_self l)
    apply X_sub_C_pow_dvd_iff.mp
    exact dvd_mul_of_dvd_left (hDvd' i (l + 1) (by omega)) _
  · simp

end EValuesFactorization
