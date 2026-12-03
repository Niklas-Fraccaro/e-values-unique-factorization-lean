import EValuesFactorization.FourierPhaseWeylAction
import Stage53FourierNormalOrdering
import Mathlib.Data.Nat.Choose.Sum

/-! Normal ordering identifies the actual Stage53 polynomial with the Weyl Fourier transform. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators

namespace EValuesFactorization.WeylAlgebra

variable {K : Type*} [Field K] [CharZero K]

local notation "W" => WeylAlgebra K
local notation "Z" => z K
local notation "D" => differentiation K

omit [CharZero K] in
private theorem partial_mul_coordinate_pow (n : ℕ) :
    D * Z ^ n = Z ^ n * D + Polynomial.aeval Z ((X ^ n : K[X]).derivative) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      D * Z ^ (n + 1) = ((D * Z ^ n) * Z) := by rw [pow_succ, mul_assoc]
      _ = Z ^ n * Z * D + (Z ^ n + Polynomial.aeval Z ((X ^ n : K[X]).derivative) * Z) := by
        rw [ih, add_mul, mul_assoc (Z ^ n) D, partial_mul_z, mul_add, mul_one, mul_assoc, add_assoc]
      _ = _ := by
        rw [pow_succ Z n, pow_succ (X : K[X]) n, derivative_mul, derivative_X, map_add,
          map_mul (Polynomial.aeval Z), map_mul (Polynomial.aeval Z), aeval_X, map_one,
          map_pow (Polynomial.aeval Z), aeval_X, mul_one]
        abel

private theorem partial_mul_polynomial (P : K[X]) :
    D * Polynomial.aeval Z P = Polynomial.aeval Z P * D + Polynomial.aeval Z P.derivative := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add, derivative_add, hp, hq, add_mul, mul_add]
    abel
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, map_mul, map_mul, aeval_C, map_pow, aeval_X,
      ← mul_assoc, ← Algebra.commutes c D, mul_assoc, partial_mul_coordinate_pow,
      mul_add, ← mul_assoc]

set_option maxHeartbeats 1300000 in
private theorem partial_pow_mul_polynomial (P : K[X]) (n : ℕ) :
    D ^ n * Polynomial.aeval Z P =
      ∑ ab ∈ Finset.antidiagonal n,
        n.choose ab.1 • (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[ab.1] P) * D ^ ab.2) := by
  let g (a b : ℕ) := Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[a] P) * D ^ b
  change D ^ n * Polynomial.aeval Z P = ∑ ab ∈ Finset.antidiagonal n, n.choose ab.1 • g ab.1 ab.2
  induction n with
  | zero => simp [g]
  | succ n ih =>
    have hStep (a b : ℕ) : D * g a b = g a (b + 1) + g (a + 1) b := by
      dsimp only [g]
      rw [← mul_assoc, partial_mul_polynomial, add_mul, mul_assoc, ← pow_succ', Function.iterate_succ_apply']
    have hScale (a b : ℕ) : D * (n.choose a • g a b) = n.choose a • (D * g a b) := by
      simp only [nsmul_eq_mul]
      rw [← mul_assoc D _, ← (Nat.cast_commute (n.choose a) D).eq, mul_assoc]
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum, Finset.sum_antidiagonal_choose_succ_nsmul g n]
    simp only [hScale, hStep, nsmul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hab).symm]

private theorem partial_pow_mul_polynomial_fin (P : K[X]) (j d : ℕ) (hj : j ≤ d) :
    D ^ j * Polynomial.aeval Z P =
      ∑ l : Fin (d + 1), j.choose l.val •
        (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[j-l.val] P) * D ^ l.val) := by
  let f (l : ℕ) := j.choose l • (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[j-l] P) * D ^ l)
  rw [partial_pow_mul_polynomial]
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ab =>
    j.choose ab.1 • (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[ab.1] P) * D ^ ab.2))]
  change (∑ ab ∈ Finset.antidiagonal j,
    j.choose ab.2 • (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[ab.2] P) * D ^ ab.1)) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    j.choose b • (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[b] P) * D ^ a)) j]
  change (∑ l ∈ Finset.range (j + 1), j.choose (j - l) •
    (Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[j - l] P) * D ^ l)) =
      ∑ l : Fin (d + 1), f l.val
  rw [Fin.sum_univ_eq_sum_range f]
  calc
    _ = ∑ l ∈ Finset.range (j + 1), f l := by
      apply Finset.sum_congr rfl
      intro l hl
      dsimp only [f]
      rw [Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp hl))]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj))
      intro l _ hl
      change j.choose l • _ = 0
      rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hl; omega), zero_smul]

set_option maxHeartbeats 1500000 in
/-- The literal normal ordering used by `stage53_fourierCoeff` represents
Weyl Fourier of the very same finite source array. -/
theorem fourier_scalarTuple_eq_stage53 {r d : ℕ} (a : Fin (r + 1) → Fin (d + 1) → K) :
    fourier K (scalarTuple r (fun i => ∑ j : Fin (d + 1), C (a i j) * X ^ j.val)) =
      scalarTuple d (stage53_fourierCoeff a) := by
  simp only [scalarTuple, stage53_fourierCoeff_eq_unfiltered, map_sum, map_mul, map_pow, aeval_C,
    aeval_X, AlgEquiv.commutes, fourier_z, fourier_partial, Finset.sum_mul]
  let t (i : Fin (r + 1)) (j l : Fin (d + 1)) :=
    algebraMap K W ((-1 : K) ^ j.val * a i j * (j.val.choose l.val : K)) *
      Polynomial.aeval Z ((Polynomial.derivative : K[X] → K[X])^[j.val-l.val] (X ^ i.val)) * D ^ l.val
  have h (i : Fin (r + 1)) (j : Fin (d + 1)) :
      algebraMap K W (a i j) * (-D) ^ j.val * Z ^ i.val = ∑ l : Fin (d + 1), t i j l := by
    have hNeg : -D = (-1 : W) * D := (neg_one_mul D).symm
    have hSign : (-1 : W) ^ j.val = algebraMap K W ((-1 : K) ^ j.val) := by rw [map_pow, map_neg, map_one]
    rw [hNeg, (Commute.one_left D).neg_left.mul_pow, hSign,
      ← mul_assoc (algebraMap K W (a i j)), ← map_mul, mul_comm (a i j), mul_assoc]
    have hZ : Z ^ i.val = Polynomial.aeval Z ((X : K[X]) ^ i.val) := by
      rw [map_pow (Polynomial.aeval Z), aeval_X]
    rw [hZ]
    rw [partial_pow_mul_polynomial_fin (X ^ i.val) j.val d (Nat.le_of_lt_succ j.isLt), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [t, nsmul_eq_mul, map_mul, map_natCast, mul_assoc]
  simp_rw [h]
  calc
    (∑ i, ∑ j, ∑ l, t i j l) = ∑ i, ∑ l, ∑ j, t i j l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ l, ∑ i, ∑ j, t i j l := Finset.sum_comm
    _ = _ := by simp only [t, map_mul, map_pow, map_natCast]

end EValuesFactorization.WeylAlgebra
