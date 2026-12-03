import EValuesFactorization.ArithmeticLaurentRecognition
import EValuesFactorization.LaurentCoefficientDerivation
import EValuesFactorization.LaurentGCoefficientArithmetic
import EValuesFactorization.RationalFourierLogRow
import FallingSymbolIntegralDilations
import LogJetLCMExponential

/-! Factorial-normalized arithmetic is unchanged by finite Laurent linear combinations. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

local notation "κ" => StrictEUnit.AlgebraicComplex
local notation "S" => LaurentSeries κ

private theorem strictEArithmetic_natCoefficients :
    HasStrictEArithmetic (fun n : ℕ => (n : κ)) := by
  refine ⟨2, by norm_num, ?_, fun _ => 1, fun _ => Nat.one_pos, ?_, ?_⟩
  · intro σ n
    rw [map_natCast, Complex.norm_natCast]
    exact_mod_cast (Nat.le_succ n).trans (Nat.lt_two_pow_self (n := n + 1)).le
  · intro n
    simpa only [Nat.cast_one] using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      : (1 : ℝ) ≤ 2 ^ (n + 1))
  · intro n j _
    simpa only [Nat.cast_one, one_mul, map_natCast] using strictE_natCast_isIntegral j

private theorem strictEArithmetic_reciprocalSuccessor :
    HasStrictEArithmetic (fun n : ℕ => ((n + 1 : ℕ) : κ)⁻¹) := by
  refine ⟨16, by norm_num, ?_, fun n => logJetLCM (n + 1),
    fun _ => logJetLCM_pos _, fun _ => logJetLCM_real_le_sixteen_pow _, ?_⟩
  · intro σ n
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n) : 1 ≤ n + 1)
    exact (inv_le_one_of_one_le₀ hn).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
  · intro n j hj
    have h := integral_nat_quotient_of_dvd (K := ℂ) (logJetLCM (n + 1)) (j + 1)
      (Nat.succ_pos j) (logJetLCM_dvd _ _ (Nat.succ_pos j) (Nat.succ_le_succ hj))
    simpa only [div_eq_mul_inv, map_inv₀, map_natCast] using h

private def factorialCoeff (f : S) (n : ℕ) : κ :=
  (n.factorial : κ) * f.coeff (n : ℤ)

private theorem monomial_mul_coeff (z n : ℤ) (c : κ) (f : S) :
    (single z c * f).coeff n = c * f.coeff (n - z) := by
  conv_lhs => rw [show n = (n - z) + z by omega]
  rw [coeff_single_mul_add]

section Arithmetic

variable {P : (ℕ → κ) → Prop} (laws : LaurentCoefficientArithmeticLaws P)
  (hStrict : ∀ {a : ℕ → κ}, HasStrictEArithmetic a → P a)
  (hMul : ∀ {a b : ℕ → κ}, P a → P b → P (fun n => a n * b n))
  (hShift : ∀ {a : ℕ → κ}, P a → P (fun n => a (n + 1)))

include laws hStrict hMul in
private theorem factorialCoeff_shift_one (f : S) (hf : P (factorialCoeff f)) :
    P (factorialCoeff (single (1 : ℤ) (1 : κ) * f)) := by
  let prev (n : ℕ) := if n = 0 then (0 : κ) else factorialCoeff f (n - 1)
  have hPrev : P prev := laws.earlier hf (fun n => by
    by_cases hn : n = 0
    · exact Or.inl (if_pos hn)
    · exact Or.inr ⟨n - 1, Nat.sub_le _ _, if_neg hn⟩)
  have hPulse := hStrict (algebraic_scalar_exp_arithmetic (f.coeff (-1 : ℤ)) 0)
  have h := laws.add (hMul (hStrict strictEArithmetic_natCoefficients) hPrev) hPulse
  convert h using 1
  funext n
  cases n with
  | zero =>
    simp [factorialCoeff, monomial_mul_coeff, prev]
  | succ n =>
    have hIndex : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    simp only [factorialCoeff, monomial_mul_coeff, one_mul, Nat.succ_eq_add_one, hIndex,
      Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, zero_pow (Nat.succ_ne_zero n),
      mul_zero, add_zero, Nat.factorial_succ, Nat.cast_mul]
    exact mul_assoc _ _ _

include hStrict hMul hShift in
private theorem factorialCoeff_shift_neg_one (f : S) (hf : P (factorialCoeff f)) :
    P (factorialCoeff (single (-1 : ℤ) (1 : κ) * f)) := by
  have h := hMul (hStrict strictEArithmetic_reciprocalSuccessor) (hShift hf)
  convert h using 1
  funext n
  have hIndex : (n : ℤ) - (-1) = ((n + 1 : ℕ) : ℤ) := by omega
  have hNZ : (((n + 1 : ℕ) : κ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [factorialCoeff, monomial_mul_coeff, one_mul, hIndex, Nat.factorial_succ, Nat.cast_mul,
    ← mul_assoc, inv_mul_cancel₀ hNZ, one_mul]

include laws hStrict hMul hShift in
private theorem factorialCoeff_shift (f : S) (hf : P (factorialCoeff f)) (z : ℤ) :
    P (factorialCoeff (single z (1 : κ) * f)) := by
  induction z using Int.induction_on with
  | hz => simpa only [single_zero_one, one_mul] using hf
  | hp k ih =>
    simpa only [← mul_assoc, single_mul_single, one_mul, add_comm] using
      factorialCoeff_shift_one laws hStrict hMul _ ih
  | hn k ih =>
    have h := factorialCoeff_shift_neg_one hStrict hMul hShift _ ih
    rw [← mul_assoc, single_mul_single, one_mul, show (-1 : ℤ) + -(k : ℤ) = -(k : ℤ) - 1
      by omega] at h
    exact h

include laws hStrict hMul hShift in
private theorem factorialCoeff_laurentPolynomial_mul (w : LaurentPolynomial κ)
    (f : S) (hf : P (factorialCoeff f)) :
    P (factorialCoeff (laurentPolynomialToSeries w * f)) := by
  induction w using LaurentPolynomial.induction_on' with
  | add v w hv hw =>
    have hMap : laurentPolynomialToSeries (v + w) =
        laurentPolynomialToSeries v + laurentPolynomialToSeries w :=
      (laurentPolynomialToSeries (k := κ)).map_add v w
    rw [hMap, add_mul]
    convert laws.add hv hw using 1
    funext n
    simp only [factorialCoeff, coeff_add, mul_add]
  | C_mul_T z c =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToSeries_single,
      show single z c * f = single (0 : ℤ) c * (single z 1 * f) by
        rw [← mul_assoc, single_mul_single, zero_add, mul_one]]
    convert laws.const_mul (factorialCoeff_shift laws hStrict hMul hShift f hf z) c using 1
    funext n
    simp only [factorialCoeff, monomial_mul_coeff, sub_zero]
    exact mul_left_comm _ _ _

include laws in
private theorem factorialCoeff_sum {ι : Type*} (w : Finset ι) (f : ι → S)
    (hf : ∀ i ∈ w, P (factorialCoeff (f i))) :
    P (factorialCoeff (∑ i ∈ w, f i)) := by
  classical
  induction w using Finset.induction_on with
  | empty =>
    convert laws.zero using 1
    funext n
    simp only [Finset.sum_empty, factorialCoeff, coeff_zero, mul_zero]
  | @insert i w hi ih =>
    rw [Finset.sum_insert hi]
    convert laws.add (hf i (Finset.mem_insert_self _ _))
      (ih fun l hl => hf l (Finset.mem_insert_of_mem hl)) using 1
    funext n
    simp only [factorialCoeff, coeff_add, mul_add]

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

include laws hStrict hMul hShift in
private theorem factorialCoeff_sourceRow (e : K →+* κ)
    (p : Matrix ι ι (K⸨X⸩)[X])
    (hp : ∀ i j t, ∃ m, P (shiftedLaurentFactorialCoefficients e m ((p i j).coeff t)))
    (j : ι) (w : ι → LaurentPolynomial K) (t : ℕ) :
    P (fun n => e ((n.factorial : K) *
      ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) w).coeff
        (n : ℤ)).coeff t)) := by
  let g : (K⸨X⸩)[X] := ∑ i, Polynomial.C (laurentPolynomialToSeries (w i)) * p i j
  have hg : logPolynomialToCoefficientSeries g =
      logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) w := by
    change logPolynomialToCoefficientSeries g =
      ∑ i, logLaurentPolynomialEmbedding (w i) * logPolynomialToCoefficientSeries (p i j)
    simp only [g, map_sum, map_mul, logPolynomialToCoefficientSeries_C, logLaurentPolynomialEmbedding,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
    rfl
  simp only [← hg, logPolynomialToCoefficientSeries_double_coeff, map_mul, map_natCast,
    ← laurentSeriesMap_coeff]
  change P (factorialCoeff (laurentSeriesMap e (g.coeff t)))
  let row : ι → S := fun i =>
    laurentPolynomialToSeries (mapLaurentPolynomialCoefficients e (w i)) *
      laurentSeriesMap e ((p i j).coeff t)
  have hRow : laurentSeriesMap e (g.coeff t) = ∑ i, row i := by
    simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, map_sum, map_mul, row]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext n
    simp only [laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff, mapLaurentPolynomialCoefficients_apply]
  rw [hRow]
  apply factorialCoeff_sum laws
  intro i _
  apply factorialCoeff_laurentPolynomial_mul laws hStrict hMul hShift
  obtain ⟨m, hm⟩ := hp i j t
  let f := laurentSeriesMap e ((p i j).coeff t)
  have hStart : P (factorialCoeff (single (m : ℤ) (1 : κ) * f)) := by
    convert hm using 1
    funext n
    simp only [shiftedLaurentFactorialCoefficients, factorialCoeff, monomial_mul_coeff, one_mul, f,
      laurentSeriesMap_coeff, map_mul, map_natCast]
  have hBack := factorialCoeff_shift laws hStrict hMul hShift _ hStart (-(m : ℤ))
  simpa only [← mul_assoc, single_mul_single, neg_add_cancel, one_mul, single_zero_one, f] using hBack

end Arithmetic

/-- Arithmetic of the entire numerator of every individual log mode
gives arithmetic of every original Laurent row in factorial normalization. -/
theorem rationalFourierSourceArithmetic_rows_of_shiftedModes
    {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (e : K →+* κ) (p : Matrix ι ι (K⸨X⸩)[X]) :
    let mode (i j : ι) (t m : ℕ) := shiftedLaurentFactorialCoefficients e m ((p i j).coeff t)
    let row (j : ι) (w : ι → LaurentPolynomial K) (t n : ℕ) :=
      e ((n.factorial : K) *
        ((logLaurentRowFunctional (fun i => logPolynomialToCoefficientSeries (p i j)) w).coeff
          (n : ℤ)).coeff t)
    ((∀ i j t, ∃ m, HasStrictEArithmetic (mode i j t m)) →
      ∀ j w t, HasStrictEArithmetic (row j w t)) ∧
    ((∀ i j t, ∃ m, HasWideEArithmetic (mode i j t m)) →
      ∀ j w t, HasWideEArithmetic (row j w t)) := by
  exact ⟨factorialCoeff_sourceRow strictLaurentCoefficientArithmeticLaws (fun h => h)
      strictEArithmetic_mul strictEArithmetic_derivative e p,
    factorialCoeff_sourceRow wideLaurentCoefficientArithmeticLaws hasWideEArithmetic_of_strict
      HasWideEArithmetic.mul_pointwise HasWideEArithmetic.shift e p⟩

end EValuesFactorization
