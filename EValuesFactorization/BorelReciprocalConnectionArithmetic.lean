import EValuesFactorization.RationalReciprocalConnectionPrefix
import EValuesFactorization.ConnectionNumeratorDegree
import WideE.ReciprocalRegularity

/-! Polynomial clearing and denominator preservation for the reciprocal connection. -/

noncomputable section

open Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K] {r : ℕ}

local notation "F" => RatFunc K
local notation "x" => (RatFunc.X : F)
local notation "e" => (algebraMap K[X] F)
local notation "σ" => (rationalFourierReciprocal (K := K) 1 one_ne_zero)

local instance (priority := 2500) reciprocalArithmeticSelfModule : Module F F := Semiring.toModule
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

omit [CharZero K] in
private theorem e_injective : Function.Injective (e : K[X] →+* F) := IsFractionRing.injective K[X] F

omit [CharZero K] in
private theorem reciprocal_X : σ x = x⁻¹ := by rw [rationalFourierReciprocal_X, pow_one]

omit [CharZero K] in
private theorem polynomialEval_rationalCoordinate (P : K[X]) : P.eval₂ (algebraMap K F) x = e P := by
  have h : eval₂RingHom (algebraMap K F) x = (e : K[X] →+* F) := by
    apply Polynomial.ringHom_ext
    · intro a
      change (C a).eval₂ (algebraMap K F) x = e (C a)
      rw [eval₂_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    · change (X : K[X]).eval₂ (algebraMap K F) x = e X
      rw [eval₂_X, RatFunc.algebraMap_X]
  exact RingHom.congr_fun h P

omit [CharZero K] in
private theorem polynomialEval_rationalReciprocal (P : K[X]) : P.eval₂ (algebraMap K F) x⁻¹ = σ (e P) := by
  have h : eval₂RingHom (algebraMap K F) x⁻¹ = (σ).toRingHom.comp e := by
    apply Polynomial.ringHom_ext
    · intro a
      change (C a).eval₂ (algebraMap K F) x⁻¹ = σ (e (C a))
      rw [eval₂_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      exact ((σ).commutes a).symm
    · change (X : K[X]).eval₂ (algebraMap K F) x⁻¹ = σ (e X)
      rw [eval₂_X, RatFunc.algebraMap_X, reciprocal_X]
  exact RingHom.congr_fun h P

omit [CharZero K] in
theorem map_reflect_eq_rationalReciprocal (D : ℕ) (P : K[X]) (hP : P.natDegree ≤ D) :
    e (P.reflect D) = x ^ D * σ (e P) := by
  letI : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reflect_mul_pow (algebraMap K F) x⁻¹ D P hP
  rw [invOf_eq_inv, inv_inv, polynomialEval_rationalCoordinate, polynomialEval_rationalReciprocal,
    inv_pow] at h
  calc
    e (P.reflect D) = x ^ D * (e (P.reflect D) * (x ^ D)⁻¹) := by
      rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), mul_one]
    _ = _ := by rw [h]

/-- The reflected cleared numerator is the exact rational reciprocal
pullback of the same original connection. -/
theorem borelReciprocalConnection_clearing (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (A : Matrix (Fin r) (Fin r) F) (D : ℕ) (hTDegree : T.natDegree ≤ D)
    (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (hClear : ∀ i j, e (U i j) = e T * A i j) (i j : Fin r) :
    e (-(U i j).reflect D) = e (X * T.reflect (D + 1)) * ((-(σ x) ^ 2) • A.map σ) i j := by
  have hx : (x : F) ≠ 0 := RatFunc.X_ne_zero
  rw [map_neg, map_reflect_eq_rationalReciprocal _ _ (hUDegree i j), map_mul, RatFunc.algebraMap_X,
    map_reflect_eq_rationalReciprocal _ _ (hTDegree.trans (Nat.le_succ D)), Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, reciprocal_X, hClear i j, map_mul, inv_pow, pow_succ x D, pow_two]
  calc
    _ = -(x ^ D * (σ (e T) * σ (A i j))) * ((x * x) * (x * x)⁻¹) := by
      rw [mul_inv_cancel₀ (mul_ne_zero hx hx), mul_one]
    _ = _ := by ring

omit [CharZero K] in
private theorem reciprocalClearing_term (y t p : F) (hy : y ≠ 0) (ht : t ≠ 0)
    (D N k : ℕ) (hk : k ≤ N) :
    let R := y ^ (D + 1) * t
    (y * R) ^ N * (y⁻¹) ^ (N + k) * (p / t ^ k) = R ^ (N - k) * (y ^ (D * k) * p) := by
  let R := y ^ (D + 1) * t
  have hPower : R ^ N = R ^ (N - k) * (y ^ (D * k) * y ^ k * t ^ k) := by
    have hR : R ^ k = y ^ (D * k) * y ^ k * t ^ k := by
      dsimp only [R]
      rw [mul_pow, pow_succ, mul_pow, ← pow_mul]
    calc
      R ^ N = R ^ ((N - k) + k) := by rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [pow_add, hR]
  change (y * R) ^ N * (y⁻¹) ^ (N + k) * (p / t ^ k) = _
  rw [mul_pow, pow_add, inv_pow, inv_pow, div_eq_mul_inv, hPower]
  calc
    _ = (y ^ N * (y ^ N)⁻¹) * (y ^ k * (y ^ k)⁻¹) * (t ^ k * (t ^ k)⁻¹) *
        (R ^ (N - k) * (y ^ (D * k) * p)) := by ring
    _ = _ := by simp [hy, ht, R]

/-- Choose one degree bound for all old coefficients. This reciprocal
clearing gives a literal binomial expression for every divided numerator. -/
theorem dividedPolynomialConnectionSequence_reciprocal (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X])
    (D : ℕ) (hT : T ≠ 0) (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (n : ℕ) (i j : Fin r) :
    let S := X * T.reflect (D + 1)
    let V := fun i j => -(U i j).reflect D
    dividedPolynomialConnectionSequence S V (n + 1) i j =
      C ((-1 : K) ^ (n + 1)) * ∑ l ∈ Finset.range (n + 1),
        C (n.choose l : K) * (T.reflect (D + 1)) ^ (n - l) *
          (dividedPolynomialConnectionSequence T U (l + 1) i j).reflect (D * (l + 1)) := by
  let R := T.reflect (D + 1)
  let S := X * R
  let V : Matrix (Fin r) (Fin r) K[X] := fun i j => -(U i j).reflect D
  let A : Matrix (Fin r) (Fin r) F := fun i j => e (U i j) / e T
  let A' : Matrix (Fin r) (Fin r) F := (-(σ x) ^ 2) • A.map σ
  let t := σ (e T)
  have ht : t ≠ 0 := by simpa only [t, map_zero] using (σ).injective.ne (e_injective.ne hT)
  have hx : (x : F) ≠ 0 := RatFunc.X_ne_zero
  have hR : e R = x ^ (D + 1) * t := map_reflect_eq_rationalReciprocal _ _ (hTDegree.trans (Nat.le_succ D))
  have hS : S ≠ 0 := mul_ne_zero X_ne_zero (reflect_eq_zero_iff.not.mpr hT)
  have hA (u v : Fin r) : e (U u v) = e T * A u v := by
    change e (U u v) = e T * (e (U u v) / e T)
    rw [mul_div, mul_comm (e T), mul_div_cancel_right₀ _ (by simpa only [map_zero] using e_injective.ne hT)]
  have hA' (u v : Fin r) : e (V u v) = e S * A' u v := by
    exact borelReciprocalConnection_clearing T U A D hTDegree hUDegree hA u v
  have hNew := divided_rationalConnectionSequence_eq_cleared_quotient A' S hS V hA' (n + 1) i j
  have hOld (l : ℕ) := divided_rationalConnectionSequence_eq_cleared_quotient A T hT U hA (l + 1) i j
  have hFormula := rationalReciprocal_dividedMatrixSequence A n i j
  rw [hNew] at hFormula
  simp_rw [hOld] at hFormula
  change dividedPolynomialConnectionSequence S V (n + 1) i j = _
  apply e_injective
  have hSN : e (S ^ (n + 1)) ≠ 0 := by simpa only [map_zero] using e_injective.ne (pow_ne_zero _ hS)
  have hCleared := (div_eq_iff hSN).mp hFormula
  rw [hCleared, mul_comm _ (e (S ^ (n + 1)))]
  simp only [map_mul, map_sum, map_pow, map_C, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
    map_neg, map_one, map_natCast, mul_assoc]
  rw [← mul_assoc, mul_comm (e S ^ (n + 1)), mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hln : l ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hDegree := natDegree_dividedPolynomialConnectionSequence_le T U D hTDegree hUDegree (l + 1) i j
  rw [map_div₀, map_pow, map_reflect_eq_rationalReciprocal _ _ hDegree, reciprocal_X, ← mul_assoc]
  have hSmap : e S = x * e R := by rw [show S = X * R from rfl, map_mul, RatFunc.algebraMap_X]
  rw [mul_comm (e S ^ (n + 1)) (n.choose l : F), mul_assoc, hSmap]
  change (n.choose l : F) * ((x * e R) ^ (n + 1) *
      ((x⁻¹) ^ (n + l + 2) * (σ (e (dividedPolynomialConnectionSequence T U (l + 1) i j)) / t ^ (l + 1)))) = _
  rw [hR, ← mul_assoc ((x * (x ^ (D + 1) * t)) ^ (n + 1)),
    show n + l + 2 = (n + 1) + (l + 1) by omega,
    reciprocalClearing_term x t _ hx ht D (n + 1) (l + 1) (Nat.succ_le_succ hln), Nat.succ_sub_succ_eq_sub]

omit [CharZero K] in
theorem isIntegral_coeff_mul_of_integral_prefix (P Q : K[X]) (d : K)
    (hP : ∀ l, IsIntegral ℤ (P.coeff l)) (hQ : ∀ l, IsIntegral ℤ (d * Q.coeff l)) (l : ℕ) :
    IsIntegral ℤ (d * (P * Q).coeff l) := by
  rw [coeff_mul, Finset.mul_sum]
  apply IsIntegral.sum
  intro p _
  rw [mul_left_comm]
  exact (hP p.1).mul (hQ p.2)

omit [CharZero K] in
theorem isIntegral_coeff_pow_of_integral (P : K[X]) (hP : ∀ l, IsIntegral ℤ (P.coeff l))
    (n l : ℕ) : IsIntegral ℤ ((P ^ n).coeff l) := by
  induction n generalizing l with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | succ n ih =>
    rw [pow_succ']
    simpa only [one_mul] using isIntegral_coeff_mul_of_integral_prefix P (P ^ n) 1 hP
      (fun l => by simpa only [one_mul] using ih l) l

/-- When the old denominator polynomial is integral, reciprocation keeps
the same positive clearing integer for every divided prefix. -/
theorem hasSubfactorialConnectionDenominators_borelReciprocal
    (T : K[X]) (U : Matrix (Fin r) (Fin r) K[X]) (D : ℕ) (hT : T ≠ 0)
    (hTDegree : T.natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (hTInt : ∀ l, IsIntegral ℤ (T.coeff l)) (hArith : HasSubfactorialConnectionDenominators T U) :
    HasSubfactorialConnectionDenominators (X * T.reflect (D + 1)) (fun i j => -(U i j).reflect D) := by
  intro ε hε
  obtain ⟨C₀, hC₀, hBound⟩ := hArith ε hε
  refine ⟨C₀, hC₀, fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨d, hd, hdb, fun m hm i j l => ?_⟩
  cases m with
  | zero =>
    simpa only [dividedPolynomialConnectionSequence, polynomialConnectionSequence, Nat.factorial_zero] using hInt 0 hm i j l
  | succ m =>
    rw [dividedPolynomialConnectionSequence_reciprocal T U D hT hTDegree hUDegree,
      coeff_C_mul, mul_left_comm (d : K), finset_sum_coeff, Finset.mul_sum]
    apply (isIntegral_one.neg.pow (m + 1)).mul
    apply IsIntegral.sum
    intro a ha
    have ham : a ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    rw [mul_assoc, coeff_C_mul, mul_left_comm (d : K)]
    have hChooseZ : IsIntegral ℤ (algebraMap ℤ K (m.choose a : ℤ)) := isIntegral_algebraMap
    have hChoose : IsIntegral ℤ (m.choose a : K) := by simpa only [map_natCast] using hChooseZ
    apply hChoose.mul
    apply isIntegral_coeff_mul_of_integral_prefix
    · apply isIntegral_coeff_pow_of_integral
      intro k
      rw [coeff_reflect]
      exact hTInt _
    · intro k
      rw [coeff_reflect]
      exact hInt (a + 1) ((Nat.succ_le_succ ham).trans hm) i j _

end EValuesFactorization
