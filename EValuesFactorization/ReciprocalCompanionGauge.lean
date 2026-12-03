import EValuesFactorization.BorelReciprocalConnectionArithmetic
import ReciprocalGaugeCoefficients
import FundamentalMatrixConstants

/-! The exact derivative-jet gauge for the reciprocal scalar companion. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K]

local notation "F" => RatFunc K
local notation "e" => (algebraMap K[X] F)
local notation "z" => (RatFunc.X : F)
local notation "δ" => (stage14_rationalOrdinaryDerivation : Derivation K F F)
local notation "σ" => (rationalFourierReciprocal (K := K) 1 one_ne_zero)

local instance (priority := 2500) reciprocalCompanionSelfModule : Module F F := Semiring.toModule
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000

/-- The literal integer-polynomial triangular gauge from reciprocal jets
to the pulled original derivative jets. -/
def reciprocalCompanionJetGauge (r : ℕ) : Matrix (Fin r) (Fin r) K[X] :=
  fun i j => reciprocalGaugeCoefficient i.val j.val

/-- The actual new companion coefficients are obtained by dividing the
original gauged reciprocal numerator by its own leading coefficient. -/
def reciprocalCompanionCoefficients (r : ℕ) (p : Fin (r + 1) → K[X]) (j : Fin r) : F :=
  -e (reciprocalSourcePolynomial r (reciprocalCommonDegree r p) p j.val) /
    e (reciprocalSourcePolynomial r (reciprocalCommonDegree r p) p r)

private theorem companion_mul_entry (n : ℕ) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (c : Fin (n + 1) → F) (i j : Fin (n + 1)) :
    (P * Matrix.of (minimalDerivativeCompanion (n + 1) c)) i j =
      (if j.val = 0 then 0 else P i ⟨j.val - 1, by have := j.isLt; omega⟩) + P i (Fin.last n) * c j := by
  classical
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.of_apply, minimalDerivativeCompanion, Fin.coe_castSucc, Fin.val_last,
    Nat.add_lt_add_iff_right, lt_self_iff_false, if_false]
  congr 1
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    apply Finset.sum_eq_zero
    intro l _
    have hne : j.val ≠ l.val + 1 := by omega
    have hl : l.val < n := l.isLt
    simp [hl, hne]
  · rw [if_neg hj]
    let l₀ : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hl₀ : (l₀.castSucc : Fin (n + 1)) = ⟨j.val - 1, by have := j.isLt; omega⟩ := rfl
    rw [Finset.sum_eq_single l₀]
    · have hEq : j.val = l₀.val + 1 := by dsimp [l₀]; omega
      rw [if_pos l₀.isLt, if_pos hEq, mul_one, hl₀]
    · intro l _ hne
      have hNe : j.val ≠ l.val + 1 := by
        intro heq
        apply hne
        apply Fin.ext
        dsimp [l₀]
        omega
      rw [if_pos l.isLt, if_neg hNe, mul_zero]
    · simp

private theorem reciprocalGauge_nonzero_top (i : ℕ) : e (reciprocalGaugeCoefficient i i) ≠ 0 := by
  simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne (reciprocalGaugeCoefficient_diagonal_ne_zero (K := K) i)

private theorem reciprocalGauge_step (i j : ℕ) :
    δ (e (reciprocalGaugeCoefficient i j)) +
      (if j = 0 then 0 else e (reciprocalGaugeCoefficient i (j - 1))) =
        (-(σ z) ^ 2) * e (reciprocalGaugeCoefficient (i + 1) j) := by
  have hz : (z : F) ≠ 0 := RatFunc.X_ne_zero
  have hσ : σ z = z⁻¹ := by rw [rationalFourierReciprocal_X, pow_one]
  rw [reciprocalGaugeCoefficient, map_sub, map_mul, map_mul, map_neg, map_pow, RatFunc.algebraMap_X,
    ← stage14_rationalOrdinaryDerivation_polynomial, hσ]
  split_ifs with hj <;> simp only [map_zero, mul_zero, sub_zero, add_zero, inv_pow]
  · rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]
  · have h : -(z ^ 2) * δ (e (reciprocalGaugeCoefficient i j)) - z ^ 2 * e (reciprocalGaugeCoefficient i (j - 1)) =
        -(z ^ 2) * (δ (e (reciprocalGaugeCoefficient i j)) + e (reciprocalGaugeCoefficient i (j - 1))) := by ring
    rw [h, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul]

/-- The pulled original companion and the exact polynomial reciprocal
companion have the literal triangular derivative-jet intertwiner. -/
theorem reciprocalCompanionJetGauge_equation (n : ℕ) (p : Fin ((n + 1) + 1) → K[X])
    (hTop : p (Fin.last (n + 1)) ≠ 0) (c : Fin (n + 1) → F)
    (hCoeff : ∀ j, e (p j.castSucc) = -e (p (Fin.last (n + 1))) * c j) :
    let r := n + 1
    let Q := (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).map e
    let A := Matrix.of (minimalDerivativeCompanion r c)
    let B := Matrix.of (minimalDerivativeCompanion r (reciprocalCompanionCoefficients r p))
    matrixDerivative δ Q + Q * B = ((-(σ z) ^ 2) • A.map σ) * Q := by
  classical
  let r := n + 1
  let d := reciprocalCommonDegree r p
  let Q : Matrix (Fin r) (Fin r) F := (reciprocalCompanionJetGauge r : Matrix (Fin r) (Fin r) K[X]).map e
  let A := Matrix.of (minimalDerivativeCompanion r c)
  let b := reciprocalCompanionCoefficients r p
  let B := Matrix.of (minimalDerivativeCompanion r b)
  let G (i j : ℕ) := e (reciprocalGaugeCoefficient i j)
  let R (j : ℕ) := e (reciprocalSourcePolynomial r d p j)
  let t := e ((p (Fin.last r)).reflect d)
  let α := -(σ z) ^ 2
  have hT : t ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne (reflect_eq_zero_iff.not.mpr hTop :
      (p (Fin.last r)).reflect d ≠ 0)
  have hDiag : G r r ≠ 0 := reciprocalGauge_nonzero_top r
  have hRef (j : Fin r) : e ((p j.castSucc).reflect d) = -t * σ (c j) := by
    rw [map_reflect_eq_rationalReciprocal _ _ (reciprocalCommonDegree_bound r p j.castSucc), hCoeff,
      map_mul, map_neg]
    change _ = -(e ((p (Fin.last r)).reflect d)) * _
    rw [map_reflect_eq_rationalReciprocal _ _ (reciprocalCommonDegree_bound r p (Fin.last r))]
    ring
  have hRTop : R r = t * G r r := by
    rw [show R r = e (reciprocalSourcePolynomial r d p r) from rfl, reciprocalSourcePolynomial_top,
      ← reciprocalGaugeCoefficient_diagonal, map_mul]
  have hRow (j : Fin r) : R j.val = t * (G r j.val - ∑ l : Fin r, σ (c l) * Q l j) := by
    rw [show R j.val = e (reciprocalSourcePolynomial r d p j.val) from rfl, reciprocalSourcePolynomial,
      map_sum, Fin.sum_univ_castSucc]
    simp only [map_mul, hRef, Fin.coe_castSucc, Fin.val_last]
    simp only [mul_sub, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    change -(∑ l : Fin r, t * σ (c l) * Q l j) + t * G r j.val =
      t * G r j.val - ∑ l : Fin r, t * (σ (c l) * Q l j)
    simp only [mul_assoc]
    ring
  have hTopRow (j : Fin r) : G r j.val + G r r * b j = ∑ l : Fin r, σ (c l) * Q l j := by
    change G r j.val + G r r * (-R j.val / R r) = _
    rw [hRTop, hRow]
    field_simp [hT, hDiag]
    ring
  change matrixDerivative δ Q + Q * B = (α • A.map σ) * Q
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, matrixDerivative_apply, show B = Matrix.of (minimalDerivativeCompanion (n + 1) b) from rfl,
    companion_mul_entry n Q b, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, ← add_assoc]
  change δ (G i.val j.val) + (if j.val = 0 then 0 else G i.val (j.val - 1)) +
    G i.val n * b j = α * (A.map σ * Q) i j
  rw [reciprocalGauge_step]
  by_cases hi : i.val < n
  · let iNext : Fin r := ⟨i.val + 1, by omega⟩
    have hZero : G i.val n = 0 := by dsimp only [G]; rw [reciprocalGaugeCoefficient_above _ _ hi, map_zero]
    have hSelected : (A.map σ * Q) i j = G (i.val + 1) j.val := by
      have hGuard : i.val + 1 < r := by omega
      simp only [Matrix.mul_apply, Matrix.map_apply, A, Matrix.of_apply, minimalDerivativeCompanion, if_pos hGuard]
      rw [Finset.sum_eq_single iNext]
      · simp [iNext, Q, G, reciprocalCompanionJetGauge]
      · intro l _ hl
        have hNe : l.val ≠ i.val + 1 := fun h => hl (Fin.ext h)
        rw [if_neg hNe, map_zero, zero_mul]
      · simp
    rw [hZero, zero_mul, add_zero, hSelected]
  · have hiLast : i = Fin.last n := by apply Fin.ext; simp; have := i.isLt; omega
    subst i
    have hD : G n n = α * G r r := by
      have hStep := reciprocalGauge_step (K := K) n r
      rw [reciprocalGaugeCoefficient_above n r (by omega), map_zero, map_zero, zero_add,
        if_neg (by omega : r ≠ 0), show r - 1 = n by omega] at hStep
      exact hStep
    have hSelected : (A.map σ * Q) (Fin.last n) j = ∑ l : Fin r, σ (c l) * Q l j := by
      simp [Matrix.mul_apply, Matrix.map_apply, A, minimalDerivativeCompanion, r]
    rw [Fin.val_last, hD, hSelected, mul_assoc α, ← mul_add, hTopRow]

end EValuesFactorization
