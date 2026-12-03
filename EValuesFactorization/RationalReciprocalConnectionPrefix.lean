import EValuesFactorization.BorelReciprocalDifferentialIterate
import EValuesFactorization.RationalFourierOrdinaryCoordinate
import MatrixDualBinomial
import Stage14RationalOrdinaryDerivation

/-! Literal divided prefixes of a rational connection under `X ↦ 1/X`. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] {r : ℕ}

local notation "F" => RatFunc K
local notation "D" => (stage14_rationalOrdinaryDerivation : Derivation K F F)
local notation "x" => (RatFunc.X : F)
local notation "e" => (algebraMap K[X] F)
local notation "σ" => (rationalFourierReciprocal (K := K) 1 one_ne_zero)

local instance (priority := 2500) reciprocalSelfModule : Module F F := Semiring.toModule
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

private theorem rationalReciprocal_X : σ x = x⁻¹ := by
  rw [rationalFourierReciprocal_X, pow_one]

private theorem rationalOrdinaryDerivation_X : D x = 1 := by
  rw [← RatFunc.algebraMap_X, stage14_rationalOrdinaryDerivation_polynomial, derivative_X, map_one]

private theorem rationalReciprocal_derivative_polynomial (P : K[X]) :
    D (σ (e P)) = D (σ x) * σ (D (e P)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, hp, hq, mul_add]
  | monomial n a =>
    have hC : e (C a) = algebraMap K F a := (IsScalarTower.algebraMap_apply K K[X] F a).symm
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      hC, AlgHom.commutes, Derivation.leibniz, Derivation.map_algebraMap, zero_smul, add_zero,
      Derivation.leibniz_pow, Derivation.leibniz_pow, rationalOrdinaryDerivation_X,
      smul_eq_mul, mul_one, nsmul_eq_mul, map_natCast]
    simp only [mul_zero, add_zero, map_mul, map_pow, map_natCast, AlgHom.commutes]
    ring

private theorem rationalReciprocal_derivative (f : F) : D (σ f) = D (σ x) * σ (D f) := by
  induction f using RatFunc.induction_on
  rename_i P Q hQ
  rw [map_div₀, Derivation.leibniz_div, Derivation.leibniz_div,
    rationalReciprocal_derivative_polynomial, rationalReciprocal_derivative_polynomial]
  simp only [smul_eq_mul, map_div₀, map_sub, map_mul, map_pow]
  have h (a b c u v : F) : b⁻¹ ^ 2 * (b * (c * u) - a * (c * v)) =
      c * (b⁻¹ ^ 2 * (b * u - a * v)) := by ring
  simpa only [map_inv₀] using h (σ (e P)) (σ (e Q)) (D (σ x)) (σ (D (e P))) (σ (D (e Q)))

private def reciprocalOldDerivation : Derivation K F F := (-x ^ 2) • D

private theorem reciprocalOldDerivation_map (f : F) : reciprocalOldDerivation (σ f) = σ (D f) := by
  change (-x ^ 2) * D (σ f) = _
  rw [rationalReciprocal_derivative, rationalReciprocal_X, Derivation.leibniz_inv, rationalOrdinaryDerivation_X,
    smul_eq_mul, mul_one, ← mul_assoc, neg_mul_neg, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),
    one_mul]

private theorem reciprocalOldDerivation_scale (f : F) :
    (-(σ x) ^ 2) * reciprocalOldDerivation f = D f := by
  change (-(σ x) ^ 2) * ((-x ^ 2) * D f) = D f
  rw [rationalReciprocal_X, ← mul_assoc, neg_mul_neg, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_mul]

private def connectionMatrixStep (d : Derivation K F F) (A : Matrix (Fin r) (Fin r) F) :
    Matrix (Fin r) (Fin r) F →+ Matrix (Fin r) (Fin r) F where
  toFun V := V.map d + V * A
  map_zero' := by simp
  map_add' V W := by
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, add_mul, map_add]
    abel

private theorem connectionMatrixStep_smul (d : Derivation K F F) (A : Matrix (Fin r) (Fin r) F)
    (c : F) (V : Matrix (Fin r) (Fin r) F) :
    connectionMatrixStep d A (c • V) = d c • V + c • connectionMatrixStep d A V := by
  change (c • V).map d + (c • V) * A = d c • V + c • (V.map d + V * A)
  rw [Matrix.smul_mul, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

private theorem matrixConnectionSequence_reciprocal_map (A : Matrix (Fin r) (Fin r) F) (n : ℕ) :
    (matrixConnectionSequence D A n).map σ =
      matrixConnectionSequence reciprocalOldDerivation (A.map σ) n := by
  classical
  induction n with
  | zero => simp [matrixConnectionSequence, Matrix.map_one]
  | succ n ih =>
    simp only [matrixConnectionSequence, Matrix.map_add, Matrix.map_mul, ih]
    ext i j
    simp only [Matrix.add_apply, Matrix.map_apply, ← ih, reciprocalOldDerivation_map, map_add]
    congr 1
    exact congrArg (fun M : Matrix (Fin r) (Fin r) F => M i j)
      (Matrix.map_mul (f := (σ).toRingHom) (L := matrixConnectionSequence D A n) (M := A))

private theorem connectionMatrixStep_reciprocal (A V : Matrix (Fin r) (Fin r) F) :
    (-(σ x) ^ 2) • connectionMatrixStep reciprocalOldDerivation (A.map σ) V =
      connectionMatrixStep D ((-(σ x) ^ 2) • A.map σ) V := by
  change (-(σ x) ^ 2) • (V.map reciprocalOldDerivation + V * A.map σ) =
    V.map D + V * ((-(σ x) ^ 2) • A.map σ)
  rw [smul_add, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, reciprocalOldDerivation_scale]

section CharZero

variable [CharZero K]

local instance reciprocalRationalCharZero : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective

private def dividedMatrixSequence (d : Derivation K F F) (A : Matrix (Fin r) (Fin r) F)
    (n : ℕ) : Matrix (Fin r) (Fin r) F :=
  (n.factorial : F)⁻¹ • matrixConnectionSequence d A n

private theorem connectionMatrixStep_divided (d : Derivation K F F) (A : Matrix (Fin r) (Fin r) F)
    (n : ℕ) : connectionMatrixStep d A (dividedMatrixSequence d A n) =
      ((n + 1 : ℕ) : F) • dividedMatrixSequence d A (n + 1) := by
  have hd : d (n.factorial : F)⁻¹ = 0 := by
    rw [d.leibniz_inv, ← map_natCast (algebraMap K F), d.map_algebraMap, smul_zero]
  unfold dividedMatrixSequence
  rw [connectionMatrixStep_smul, hd, zero_smul, zero_add, smul_smul]
  have hFactor : (n.factorial : F)⁻¹ = ((n + 1 : ℕ) : F) * ((n + 1).factorial : F)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    rw [mul_inv_rev, ← mul_assoc, mul_comm (((n + 1 : ℕ) : F)), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one]
  rw [← hFactor]
  rfl

omit [CharZero K] in
private theorem dividedMatrixSequence_reciprocal_map (A : Matrix (Fin r) (Fin r) F) (n : ℕ) :
    (dividedMatrixSequence D A n).map σ = dividedMatrixSequence reciprocalOldDerivation (A.map σ) n := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) F => M i j) (matrixConnectionSequence_reciprocal_map A n)
  change σ (matrixConnectionSequence D A n i j) = _ at h
  change σ ((n.factorial : F)⁻¹ * matrixConnectionSequence D A n i j) = (n.factorial : F)⁻¹ * _
  rw [map_mul, map_inv₀, map_natCast, h]

set_option maxHeartbeats 1300000 in
/-- The actual matrix prefix at reciprocal divided order `n+1` is an
integral binomial combination of the old divided matrices at orders `j+1`. -/
theorem rationalReciprocal_dividedMatrixSequence (A : Matrix (Fin r) (Fin r) F) (n : ℕ) :
    let A' := (-(σ x) ^ 2) • A.map σ
    ∀ i j,
    ((n + 1).factorial : F)⁻¹ * matrixConnectionSequence D A' (n + 1) i j =
      (-1 : F) ^ (n + 1) * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : F) * (σ x) ^ (n + l + 2) *
          σ (((l + 1).factorial : F)⁻¹ * matrixConnectionSequence D A (l + 1) i j) := by
  let A' := (-(σ x) ^ 2) • A.map σ
  let V := dividedMatrixSequence reciprocalOldDerivation (A.map σ)
  let W := dividedMatrixSequence D A'
  have hX : reciprocalOldDerivation (σ x) = 1 := by
    rw [reciprocalOldDerivation_map, rationalOrdinaryDerivation_X, map_one]
  have h0 : W 0 = V 0 := by simp [V, W, dividedMatrixSequence, matrixConnectionSequence]
  have hW (m : ℕ) : (-(σ x) ^ 2) • connectionMatrixStep reciprocalOldDerivation (A.map σ) (W m) =
      ((m + 1 : ℕ) : F) • W (m + 1) := by
    rw [connectionMatrixStep_reciprocal]
    exact connectionMatrixStep_divided D A' m
  have h := dividedDifferentialIterate_reciprocal reciprocalOldDerivation (σ x) hX
    (connectionMatrixStep reciprocalOldDerivation (A.map σ))
    (connectionMatrixStep_smul reciprocalOldDerivation (A.map σ)) V W h0
    (connectionMatrixStep_divided reciprocalOldDerivation (A.map σ)) hW n
  change ∀ i j, _
  intro i j
  replace h := congrArg (fun M : Matrix (Fin r) (Fin r) F => M i j) h
  simp only [W, V, ← dividedMatrixSequence_reciprocal_map A, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.map_apply, dividedMatrixSequence, smul_eq_mul, mul_assoc] at h
  simpa only [mul_assoc] using h

end CharZero

end EValuesFactorization
