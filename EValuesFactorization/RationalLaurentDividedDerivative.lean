import Stage14RationalOrdinaryDerivation
import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.Module.LinearMap.End

/-! Integral divided derivatives of Laurent monomials in the actual rational coordinate. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "F" => RatFunc K
local notation "z" => (RatFunc.X : F)
local notation "D" => (stage14_rationalOrdinaryDerivation : Derivation K F F)
local notation "e" => (algebraMap K[X] F)

private theorem rationalDerivation_coordinate : D z = 1 := by
  rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial, derivative_X, map_one]

private theorem rationalDerivation_zpow (s : ℤ) : D (z ^ s) = (s : F) * z ^ (s - 1) := by
  have hz : (z : F) ≠ 0 := RatFunc.X_ne_zero
  cases s with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Int.ofNat_eq_coe, zpow_natCast, Derivation.leibniz_pow, rationalDerivation_coordinate,
        smul_eq_mul, mul_one, nsmul_eq_mul, Int.cast_natCast, Nat.succ_sub_one,
        show ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) by omega, zpow_natCast]
  | negSucc n =>
    rw [show Int.negSucc n = -((n.succ : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      Derivation.leibniz_inv, Derivation.leibniz_pow, rationalDerivation_coordinate, smul_eq_mul,
      smul_eq_mul, mul_one, nsmul_eq_mul, Nat.succ_sub_one, Int.cast_neg, Int.cast_natCast]
    calc
      _ = -((n.succ : ℕ) : F) * ((z ^ n.succ)⁻¹ ^ 2 * z ^ n) := by ring
      _ = _ := by
        rw [← zpow_natCast z n.succ, ← zpow_neg, ← zpow_natCast ((z : F) ^ (-((n.succ : ℕ) : ℤ))) 2,
          ← zpow_mul, ← zpow_natCast z n, ← zpow_add₀ hz]
        congr 2
        omega

private theorem rationalDerivation_iterate_zpow (s : ℤ) (n : ℕ) :
    (D : F → F)^[n] (z ^ s) = (↑((descPochhammer ℤ n).eval s) : F) * z ^ (s - (n : ℤ)) := by
  induction n with
  | zero => simp [descPochhammer]
  | succ n ih =>
    have hConst : D (↑((descPochhammer ℤ n).eval s) : F) = 0 := by
      rw [← map_intCast (algebraMap K F), Derivation.map_algebraMap]
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, rationalDerivation_zpow, hConst,
      smul_zero, add_zero,
      descPochhammer_succ_right, eval_mul, eval_sub, eval_X, eval_natCast]
    push_cast
    rw [show s - (n : ℤ) - 1 = s - (n.succ : ℤ) by omega]
    simp only [smul_eq_mul, mul_assoc, Int.natCast_succ]

section CharZero

variable [CharZero K]

local instance reciprocalLaurentRatFuncCharZero : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

/-- Division by the factorial of the derivative order leaves an actual
integer binomial coefficient for every positive or negative Laurent exponent. -/
theorem rationalDividedDerivative_zpow (s : ℤ) (n : ℕ) :
    (n.factorial : F)⁻¹ * (D : F → F)^[n] (z ^ s) = (↑(Ring.choose s n) : F) * z ^ (s - (n : ℤ)) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose s n
  rw [← eval_eq_smeval, nsmul_eq_mul] at h
  rw [rationalDerivation_iterate_zpow, h, Int.cast_mul, Int.cast_natCast,
    ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

omit [CharZero K] in
private theorem rationalDerivation_iterate_mul_const (c : K) (f : F) (n : ℕ) :
    (D : F → F)^[n] (algebraMap K F c * f) = algebraMap K F c * (D : F → F)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

/-- A polynomial divided by `z^k` has a literal polynomial numerator
after a divided derivative and clearing the explicit pole `z^(k+n)`. -/
theorem rationalDividedDerivative_polynomialOverMonomial (P : K[X]) (k n : ℕ) :
    let Q := ∑ l ∈ P.support, C ((↑(Ring.choose ((l : ℤ) - k) n) : K) * P.coeff l) * X ^ l
    z ^ (k + n) * ((n.factorial : F)⁻¹ * (D : F → F)^[n] (e P / z ^ k)) = e Q := by
  have hz : (z : F) ≠ 0 := RatFunc.X_ne_zero
  let θ (l : ℕ) := algebraMap K F (P.coeff l) * z ^ ((l : ℤ) - k)
  have hP : e P / z ^ k = ∑ l ∈ P.support, θ l := by
    conv_lhs => rw [← P.sum_C_mul_X_pow_eq]
    simp only [Polynomial.sum, map_sum, div_eq_mul_inv, Finset.sum_mul, map_mul, map_pow, C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply, RatFunc.algebraMap_X]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [θ]
    rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
  have hSum : (D : F → F)^[n] (∑ l ∈ P.support, θ l) = ∑ l ∈ P.support, (D : F → F)^[n] (θ l) := by
    simpa only [Module.End.pow_apply] using (map_sum ((D).toLinearMap ^ n) θ P.support)
  change z ^ (k + n) * ((n.factorial : F)⁻¹ * (D : F → F)^[n] (e P / z ^ k)) = _
  rw [hP, hSum, Finset.mul_sum, Finset.mul_sum]
  simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_X, C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply, map_mul, map_intCast]
  apply Finset.sum_congr rfl
  intro l _
  change z ^ (k + n) * ((n.factorial : F)⁻¹ * (D : F → F)^[n] (algebraMap K F (P.coeff l) *
      z ^ ((l : ℤ) - k))) = _
  rw [rationalDerivation_iterate_mul_const, mul_left_comm ((n.factorial : F)⁻¹), rationalDividedDerivative_zpow]
  calc
    _ = (↑(Ring.choose ((l : ℤ) - k) n) : F) * algebraMap K F (P.coeff l) *
        (z ^ (k + n) * z ^ ((l : ℤ) - k - n)) := by ring
    _ = _ := by
      rw [← zpow_natCast z (k + n), ← zpow_add₀ hz,
        show ((k + n : ℕ) : ℤ) + ((l : ℤ) - k - n) = (l : ℤ) by omega, zpow_natCast]

end CharZero

end EValuesFactorization
