import EValuesFactorization.BorelReciprocalConnectionArithmetic
import EValuesFactorization.RationalLaurentDividedDerivative
import EValuesFactorization.MatrixGaugeDividedPrefix

/-! Arithmetic transport through an exact integral Laurent jet gauge. -/

noncomputable section

open Polynomial StrictEUnit WideE
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K] {r : ℕ}

local notation "F" => RatFunc K
local notation "z" => (RatFunc.X : F)
local notation "D" => (stage14_rationalOrdinaryDerivation : Derivation K F F)
local notation "e" => (algebraMap K[X] F)
local notation "g" => (Polynomial.mapRingHom (algebraMap ℤ K))

local instance (priority := 2500) laurentGaugeArithmeticSelfModule : Module F F := Semiring.toModule
local instance laurentGaugeArithmeticCharZero : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
attribute [local instance 2500] Matrix.smul Matrix.module

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 85000

private def laurentGaugeDerivativeNumerator (k n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ l ∈ P.support, C (Ring.choose ((l : ℤ) - k) n * P.coeff l) * X ^ l

private theorem dividedDerivative_gaugeNumerator (k n : ℕ) (P : ℤ[X]) :
    (n.factorial : F)⁻¹ * (D : F → F)^[n] (e (g P) / z ^ k) =
      e (g (laurentGaugeDerivativeNumerator k n P)) / z ^ (k + n) := by
  apply (eq_div_iff (pow_ne_zero _ RatFunc.X_ne_zero)).mpr
  rw [mul_comm]
  have h := rationalDividedDerivative_polynomialOverMonomial (g P) k n
  change _ = _ at h
  refine h.trans ?_
  apply congrArg e
  have hInt : Function.Injective (algebraMap ℤ K) := Int.cast_injective
  simp only [laurentGaugeDerivativeNumerator, map_sum, map_mul, map_pow, coe_mapRingHom, map_C,
    map_X, coeff_map, map_intCast, support_map_of_injective P hInt, C_eq_intCast]
  apply Finset.sum_congr rfl
  intro l _
  rw [show (algebraMap ℤ K) (Ring.choose ((l : ℤ) - k) n) =
    (↑(Ring.choose ((l : ℤ) - k) n) : K) from rfl, C_eq_intCast]

omit [CharZero K] in
private theorem laurentGauge_clearing_mul
    (τ x₀ s a b c : F) (hτ : τ ≠ 0) (hx : x₀ ≠ 0)
    (M n i j : ℕ) (hn : 1 ≤ n) (hij : i + j = n) :
    (x₀ ^ (M + 1) * τ * s) ^ n * (a / x₀ ^ (M + i) * (b / τ ^ j) * c) =
      (x₀ ^ (n * (M + 1) - (M + i)) * τ ^ (n - j) * s ^ n * a * c) * b := by
  have hJ : j ≤ n := by omega
  have hX : M + i ≤ n * (M + 1) := by
    rw [Nat.mul_succ]
    have h := Nat.mul_le_mul_right M hn
    simp only [one_mul] at h
    omega
  have hxSplit : x₀ ^ (n * (M + 1)) = x₀ ^ (n * (M + 1) - (M + i)) * x₀ ^ (M + i) := by
    rw [← pow_add, Nat.sub_add_cancel hX]
  have hτSplit : τ ^ n = τ ^ (n - j) * τ ^ j := by rw [← pow_add, Nat.sub_add_cancel hJ]
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (M + 1), hxSplit, hτSplit, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (x₀ ^ (M + i) * (x₀ ^ (M + i))⁻¹) * (τ ^ j * (τ ^ j)⁻¹) *
        ((x₀ ^ (n * (M + 1) - (M + i)) * τ ^ (n - j) * s ^ n * a * c) * b) := by ring
    _ = _ := by simp [hx, hτ]

/-- Positive divided prefixes across an integral Laurent gauge have an
explicit polynomial expression using only the old prefix through the same order. -/
theorem dividedPolynomialConnectionSequence_laurentGauge
    (T S₀ : K[X]) (U V : Matrix (Fin r) (Fin r) K[X]) (A B : Matrix (Fin r) (Fin r) F)
    (M : ℕ) (Pnum Qnum : Matrix (Fin r) (Fin r) ℤ[X]) (hT : T ≠ 0) (hS₀ : S₀ ≠ 0)
    (hClearA : ∀ i j, e (U i j) = e T * A i j)
    (hClearB : ∀ i j, e (V i j) = e (X ^ (M + 1) * T * S₀) * B i j)
    (hPQ : Pnum.map (fun p => e (g p) / z ^ M) * Qnum.map ((e : K[X] →+* F).comp g) = 1)
    (hGauge : let P := Pnum.map (fun p => e (g p) / z ^ M)
      matrixDerivative D P + P * A = B * P)
    (n : ℕ) (hn : 1 ≤ n) (i j : Fin r) :
    dividedPolynomialConnectionSequence (X ^ (M + 1) * T * S₀) V n i j =
      ∑ ab ∈ Finset.antidiagonal n, ∑ k : Fin r, ∑ l : Fin r,
        (X ^ (n * (M + 1) - (M + ab.1)) * T ^ (n - ab.2) * S₀ ^ n *
          g (laurentGaugeDerivativeNumerator M ab.1 (Pnum i k)) * g (Qnum l j)) *
          dividedPolynomialConnectionSequence T U ab.2 k l := by
  let S := X ^ (M + 1) * T * S₀
  let P := Pnum.map (fun p => e (g p) / z ^ M)
  let Q := Qnum.map ((e : K[X] →+* F).comp g)
  let C₀ (A : Matrix (Fin r) (Fin r) F) (a : ℕ) := (a.factorial : F)⁻¹ • matrixConnectionSequence D A a
  let PDer (a : ℕ) := P.map (fun c => (a.factorial : F)⁻¹ * (D : F → F)^[a] c)
  have hS : S ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) hT) hS₀
  have hRatT : e T ≠ 0 := by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hT
  have hLine : C₀ B n * P = ∑ ab ∈ Finset.antidiagonal n, PDer ab.1 * C₀ A ab.2 := by
    apply Matrix.ext
    intro u v
    simp only [C₀, PDer, Matrix.smul_mul, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.map_apply, smul_eq_mul]
    simp only [mul_assoc]
    simpa only [Matrix.mul_apply, Finset.mul_sum, mul_assoc] using
      dividedMatrixConnectionSequence_mul_gauge D A B P hGauge n u v
  have hFrame : C₀ B n = ∑ ab ∈ Finset.antidiagonal n, (PDer ab.1 * C₀ A ab.2) * Q := by
    have h := congrArg (fun Z : Matrix (Fin r) (Fin r) F => Z * Q) hLine
    dsimp only at h
    rwa [mul_assoc, show P * Q = 1 from hPQ, mul_one, Finset.sum_mul] at h
  have hNew := divided_rationalConnectionSequence_eq_cleared_quotient B S hS V hClearB n i j
  have hRatS : e (S ^ n) ≠ 0 := by simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne (pow_ne_zero n hS)
  have hNew' := (eq_div_iff hRatS).mp hNew
  have hEntry : e (dividedPolynomialConnectionSequence S V n i j) = e (S ^ n) * C₀ B n i j :=
    hNew'.symm.trans (mul_comm _ _)
  change dividedPolynomialConnectionSequence S V n i j = _
  apply (RatFunc.algebraMap_injective K)
  rw [hEntry, hFrame]
  simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_X, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, C₀, PDer, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change e S ^ n * (((ab.1.factorial : F)⁻¹ * (D : F → F)^[ab.1] (e (g (Pnum i k)) / z ^ M)) *
    ((ab.2.factorial : F)⁻¹ * matrixConnectionSequence D A ab.2 k l) * Q l j) = _
  rw [dividedDerivative_gaugeNumerator,
    divided_rationalConnectionSequence_eq_cleared_quotient A T hT U hClearA ab.2 k l, map_pow]
  have hSMap : e S = z ^ (M + 1) * e T * e S₀ := by simp only [S, map_mul, map_pow, RatFunc.algebraMap_X]
  rw [hSMap]
  exact laurentGauge_clearing_mul (e T) z (e S₀) _ _ _ hRatT RatFunc.X_ne_zero M n ab.1 ab.2 hn
    (Finset.mem_antidiagonal.mp hab)

/-- Integral Laurent jet gauges preserve the same chosen prefix clearing
integers after multiplying the ordinary polynomial clearing by the displayed factor. -/
theorem hasSubfactorialConnectionDenominators_laurentGauge
    (T S₀ : K[X]) (U V : Matrix (Fin r) (Fin r) K[X]) (A B : Matrix (Fin r) (Fin r) F)
    (M : ℕ) (Pnum Qnum : Matrix (Fin r) (Fin r) ℤ[X]) (hT : T ≠ 0) (hS₀ : S₀ ≠ 0)
    (hClearA : ∀ i j, e (U i j) = e T * A i j)
    (hClearB : ∀ i j, e (V i j) = e (X ^ (M + 1) * T * S₀) * B i j)
    (hPQ : Pnum.map (fun p => e (g p) / z ^ M) * Qnum.map ((e : K[X] →+* F).comp g) = 1)
    (hGauge : let P := Pnum.map (fun p => e (g p) / z ^ M)
      matrixDerivative D P + P * A = B * P)
    (hTInt : ∀ l, IsIntegral ℤ (T.coeff l)) (hSInt : ∀ l, IsIntegral ℤ (S₀.coeff l))
    (hArithmetic : HasSubfactorialConnectionDenominators T U) :
    HasSubfactorialConnectionDenominators (X ^ (M + 1) * T * S₀) V := by
  have hIntMap (P : ℤ[X]) (l : ℕ) : IsIntegral ℤ ((g P).coeff l) := by
    rw [coe_mapRingHom, coeff_map]
    exact isIntegral_algebraMap
  have hIntX (l : ℕ) : IsIntegral ℤ ((X : K[X]).coeff l) := by
    rw [coeff_X]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  have hMul (P Q : K[X]) (hP : ∀ l, IsIntegral ℤ (P.coeff l)) (hQ : ∀ l, IsIntegral ℤ (Q.coeff l))
      (l : ℕ) : IsIntegral ℤ ((P * Q).coeff l) := by
    simpa only [one_mul] using isIntegral_coeff_mul_of_integral_prefix P Q 1 hP (by simpa only [one_mul]) l
  intro ε hε
  obtain ⟨C₀, hC₀, hBound⟩ := hArithmetic ε hε
  refine ⟨C₀, hC₀, fun s => ?_⟩
  obtain ⟨d, hd, hdb, hInt⟩ := hBound s
  refine ⟨d, hd, hdb, fun n hn i j l => ?_⟩
  by_cases hn₀ : n = 0
  · subst n
    simpa only [dividedPolynomialConnectionSequence, polynomialConnectionSequence] using hInt 0 hn i j l
  rw [dividedPolynomialConnectionSequence_laurentGauge T S₀ U V A B M Pnum Qnum hT hS₀ hClearA hClearB hPQ
    hGauge n (Nat.one_le_iff_ne_zero.mpr hn₀)]
  simp only [finset_sum_coeff, Finset.mul_sum]
  apply IsIntegral.sum
  intro ab hab
  apply IsIntegral.sum
  intro k _
  apply IsIntegral.sum
  intro u _
  apply isIntegral_coeff_mul_of_integral_prefix
  · apply hMul
    · apply hMul
      · apply hMul
        · exact hMul _ _ (isIntegral_coeff_pow_of_integral X hIntX _)
            (isIntegral_coeff_pow_of_integral T hTInt _)
        · exact isIntegral_coeff_pow_of_integral S₀ hSInt _
      · exact hIntMap _
    · exact hIntMap _
  · intro l
    have hOrder : ab.2 ≤ n := by have := Finset.mem_antidiagonal.mp hab; omega
    exact hInt ab.2 (hOrder.trans hn) k u l

end EValuesFactorization
