import EValuesFactorization.LaurentFrobeniusTransition
import Stage15StrictEDerivativeArithmetic
import StrictEArithmeticClosure
import WideE.Arithmetic

/-! Strict and broad ordinary coefficient arithmetic across Laurent polynomial changes of basis. -/

noncomputable section

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries

namespace EValuesFactorization

local notation "𝕂" => StrictEUnit.AlgebraicComplex

/-- Coefficient arithmetic in ordinary Laurent normalization after including the
finite principal part in the prefix. -/
def HasLaurentCoefficientArithmetic (P : (ℕ → 𝕂) → Prop) (f : 𝕂⸨X⸩) : Prop :=
  ∃ L : ℤ, (∀ j < L, f.coeff j = 0) ∧ P (fun n => f.coeff (L + (n : ℤ)))

/-- The sequence operations needed for additions and Laurent polynomial gauges. -/
structure LaurentCoefficientArithmeticLaws (P : (ℕ → 𝕂) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {a b}, P a → P b → P (fun n => a n + b n)
  const_mul : ∀ {a}, P a → ∀ c : 𝕂, P (fun n => c * a n)
  earlier : ∀ {a b}, P a → (∀ n, b n = 0 ∨ ∃ m ≤ n, b n = a m) → P b

private theorem strictEArithmetic_earlier {a b : ℕ → 𝕂} (ha : HasStrictEArithmetic a)
    (h : ∀ n, b n = 0 ∨ ∃ m ≤ n, b n = a m) : HasStrictEArithmetic b := by
  obtain ⟨C, hC, hNorm, d, hd, hDsize, hInt⟩ := ha
  refine ⟨C, hC, ?_, d, hd, hDsize, ?_⟩
  · intro σ n
    rcases h n with hz | ⟨m, hm, he⟩
    · rw [hz, map_zero, norm_zero]
      positivity
    · rw [he]
      exact (hNorm σ m).trans (pow_le_pow_right₀ hC (Nat.succ_le_succ hm))
  · intro n j hj
    rcases h j with hz | ⟨m, hm, he⟩
    · simp [hz, isIntegral_zero]
    · rw [he]
      exact hInt n m (hm.trans hj)

private theorem wideEArithmetic_earlier {a b : ℕ → 𝕂} (ha : HasWideEArithmetic a)
    (h : ∀ n, b n = 0 ∨ ∃ m ≤ n, b n = a m) : HasWideEArithmetic b := by
  intro ε hε
  obtain ⟨C, hC, hNorm, d, hd, hDsize, hInt⟩ := ha ε hε
  refine ⟨C, hC, ?_, d, hd, hDsize, ?_⟩
  · intro σ n
    rcases h n with hz | ⟨m, hm, he⟩
    · rw [hz, map_zero, norm_zero]
      positivity
    · rw [he]
      have hF : (m.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hm
      exact (hNorm σ m).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hF hε.le) (zero_le_one.trans hC))
  · intro n j hj
    rcases h j with hz | ⟨m, hm, he⟩
    · simp [hz, isIntegral_zero]
    · rw [he]
      exact hInt n m (hm.trans hj)

theorem strictLaurentCoefficientArithmeticLaws : LaurentCoefficientArithmeticLaws HasStrictEArithmetic where
  zero := by simpa using algebraic_scalar_exp_arithmetic (0 : 𝕂) 1
  add := strictEArithmetic_add
  const_mul := strictEArithmetic_const_mul
  earlier := strictEArithmetic_earlier

theorem wideLaurentCoefficientArithmeticLaws : LaurentCoefficientArithmeticLaws HasWideEArithmetic where
  zero := hasWideEArithmetic_of_strict strictLaurentCoefficientArithmeticLaws.zero
  add := HasWideEArithmetic.add
  const_mul := HasWideEArithmetic.const_mul
  earlier := wideEArithmetic_earlier

section Closure

variable {P : (ℕ → 𝕂) → Prop} (laws : LaurentCoefficientArithmeticLaws P)

include laws

private theorem laurentCoefficientArithmetic_lower (f : 𝕂⸨X⸩) (L S : ℤ)
    (hZero : ∀ j < L, f.coeff j = 0) (hP : P (fun n => f.coeff (L + (n : ℤ)))) (hSL : S ≤ L) :
    P (fun n => f.coeff (S + (n : ℤ))) := by
  apply laws.earlier hP
  intro n
  by_cases hn : S + (n : ℤ) < L
  · exact Or.inl (hZero _ hn)
  · let m := (S + (n : ℤ) - L).toNat
    have hm : (m : ℤ) = S + (n : ℤ) - L := Int.toNat_of_nonneg (by omega)
    refine Or.inr ⟨m, by omega, ?_⟩
    change f.coeff (S + (n : ℤ)) = f.coeff (L + (m : ℤ))
    congr 1
    omega

private theorem laurentCoefficientArithmetic_nonnegative
    (hShift : ∀ {a : ℕ → 𝕂}, P a → P (fun n => a (n + 1))) {f : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic P f) : P (fun n : ℕ => f.coeff (n : ℤ)) := by
  obtain ⟨L, hzL, hL⟩ := hf
  let S := min L 0
  let j := (-S).toNat
  have hS : S ≤ 0 := min_le_right _ _
  have hj : (j : ℤ) = -S := Int.toNat_of_nonneg (by omega)
  have hShifted (m : ℕ) : P (fun n : ℕ => f.coeff (S + ((n + m : ℕ) : ℤ))) := by
    induction m with
    | zero =>
      simpa only [add_zero] using laurentCoefficientArithmetic_lower laws f L S hzL hL (min_le_left _ _)
    | succ m ih =>
      have he : (fun n : ℕ => f.coeff (S + ((n + (m + 1) : ℕ) : ℤ))) =
          fun n => f.coeff (S + ((n + 1 + m : ℕ) : ℤ)) := by
        funext n
        congr 1
        omega
      rw [he]
      exact hShift ih
  have he : (fun n : ℕ => f.coeff (S + ((n + j : ℕ) : ℤ))) = fun n : ℕ => f.coeff (n : ℤ) := by
    funext n
    congr 1
    omega
  simpa only [he] using hShifted j

end Closure

/-- The strict arithmetic transfers to the nonnegative coefficients used in the
ordinary-to-factorial Fourier coefficient formulas. -/
theorem strictEArithmetic_nonnegative_laurentCoefficients {f : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic HasStrictEArithmetic f) :
    HasStrictEArithmetic (fun n : ℕ => f.coeff (n : ℤ)) :=
  laurentCoefficientArithmetic_nonnegative strictLaurentCoefficientArithmeticLaws
    strictEArithmetic_derivative hf

/-- The broad arithmetic transfers to the same nonnegative coefficient sequence. -/
theorem wideEArithmetic_nonnegative_laurentCoefficients {f : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic HasWideEArithmetic f) :
    HasWideEArithmetic (fun n : ℕ => f.coeff (n : ℤ)) :=
  laurentCoefficientArithmetic_nonnegative wideLaurentCoefficientArithmeticLaws
    HasWideEArithmetic.shift hf

section Closure

variable {P : (ℕ → 𝕂) → Prop} (laws : LaurentCoefficientArithmeticLaws P)

include laws

private theorem laurentCoefficientArithmetic_zero : HasLaurentCoefficientArithmetic P 0 :=
  ⟨0, fun _ _ => rfl, laws.zero⟩

private theorem laurentCoefficientArithmetic_add {f g : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic P f) (hg : HasLaurentCoefficientArithmetic P g) :
    HasLaurentCoefficientArithmetic P (f + g) := by
  obtain ⟨L, hzL, hL⟩ := hf
  obtain ⟨M, hzM, hM⟩ := hg
  refine ⟨min L M, ?_, ?_⟩
  · intro n hn
    rw [HahnSeries.coeff_add, hzL n (hn.trans_le (min_le_left _ _)),
      hzM n (hn.trans_le (min_le_right _ _)), add_zero]
  · simp only [HahnSeries.coeff_add]
    exact laws.add
      (laurentCoefficientArithmetic_lower laws f L _ hzL hL (min_le_left _ _))
      (laurentCoefficientArithmetic_lower laws g M _ hzM hM (min_le_right _ _))

private theorem laurentCoefficientArithmetic_single_mul (m : ℤ) (c : 𝕂) {f : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic P f) : HasLaurentCoefficientArithmetic P (single m c * f) := by
  obtain ⟨L, hZero, hP⟩ := hf
  have hCoeff (j : ℤ) : (single m c * f).coeff j = c * f.coeff (j - m) := by
    conv_lhs => rw [show j = (j - m) + m by omega, coeff_single_mul_add]
  refine ⟨L + m, ?_, ?_⟩
  · intro j hj
    rw [hCoeff, hZero (j - m) (by omega), mul_zero]
  · have he : (fun n : ℕ => (single m c * f).coeff (L + m + (n : ℤ))) =
      fun n : ℕ => c * f.coeff (L + (n : ℤ)) := by
      funext n
      rw [hCoeff, show L + m + (n : ℤ) - m = L + (n : ℤ) by omega]
    rw [he]
    exact laws.const_mul hP c

/-- Multiplication by an algebraic Laurent polynomial preserves either class
of ordinary coefficient arithmetic. -/
theorem laurentCoefficientArithmetic_laurentPolynomial_mul (p : LaurentPolynomial 𝕂) {f : 𝕂⸨X⸩}
    (hf : HasLaurentCoefficientArithmetic P f) :
    HasLaurentCoefficientArithmetic P (laurentPolynomialToSeries p * f) := by
  classical
  induction p using Finsupp.induction with
  | zero =>
    rw [map_zero, zero_mul]
    exact laurentCoefficientArithmetic_zero laws
  | single_add m c q _ _ ih =>
    let q' : LaurentPolynomial 𝕂 := q
    let φ : LaurentPolynomial 𝕂 →+* 𝕂⸨X⸩ := (laurentPolynomialToSeries (k := 𝕂)).toRingHom
    change HasLaurentCoefficientArithmetic P (φ (AddMonoidAlgebra.single m c + q') * f)
    rw [φ.map_add, add_mul, show φ (AddMonoidAlgebra.single m c) = single m c from
      laurentPolynomialToSeries_single m c]
    exact laurentCoefficientArithmetic_add laws (laurentCoefficientArithmetic_single_mul laws m c hf) ih

private theorem laurentCoefficientArithmetic_sum {ι : Type*} (s : Finset ι) (f : ι → 𝕂⸨X⸩)
    (hf : ∀ i ∈ s, HasLaurentCoefficientArithmetic P (f i)) :
    HasLaurentCoefficientArithmetic P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using laurentCoefficientArithmetic_zero laws
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact laurentCoefficientArithmetic_add laws (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Once one algebraic Laurent Frobenius normalization has strict or broad
ordinary coefficient arithmetic, every other normalization has it. -/
theorem laurentCoefficientArithmetic_of_frobeniusTransition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕂⸨X⸩) (L R : Matrix ι ι 𝕂) (Y Z : (Matrix ι ι 𝕂⸨X⸩)ˣ)
    (hY : (Y : Matrix ι ι 𝕂⸨X⸩).map laurentEuler =
      A * (Y : Matrix ι ι 𝕂⸨X⸩) - (Y : Matrix ι ι 𝕂⸨X⸩) * (algebraMap 𝕂 𝕂⸨X⸩).mapMatrix L)
    (hZ : (Z : Matrix ι ι 𝕂⸨X⸩).map laurentEuler =
      A * (Z : Matrix ι ι 𝕂⸨X⸩) - (Z : Matrix ι ι 𝕂⸨X⸩) * (algebraMap 𝕂 𝕂⸨X⸩).mapMatrix R)
    (hArith : ∀ i j, HasLaurentCoefficientArithmetic P ((Y : Matrix ι ι 𝕂⸨X⸩) i j)) :
    ∀ i j, HasLaurentCoefficientArithmetic P ((Z : Matrix ι ι 𝕂⸨X⸩) i j) := by
  obtain ⟨B, hB⟩ := exists_laurentPolynomial_frobeniusTransition A L R Y Z hY hZ
  have he := congrArg (fun U : (Matrix ι ι 𝕂⸨X⸩)ˣ => (↑(Y * U) : Matrix ι ι 𝕂⸨X⸩)) hB
  have hZprod : (Y : Matrix ι ι 𝕂⸨X⸩) *
      (laurentPolynomialToSeries (k := 𝕂)).toRingHom.mapMatrix (B : Matrix ι ι (LaurentPolynomial 𝕂)) =
        (Z : Matrix ι ι 𝕂⸨X⸩) := by
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using he
  intro i j
  rw [← hZprod, Matrix.mul_apply]
  apply laurentCoefficientArithmetic_sum laws
  intro l _
  change HasLaurentCoefficientArithmetic P ((Y : Matrix ι ι 𝕂⸨X⸩) i l *
    laurentPolynomialToSeries ((B : Matrix ι ι (LaurentPolynomial 𝕂)) l j))
  rw [mul_comm]
  exact laurentCoefficientArithmetic_laurentPolynomial_mul laws _ (hArith i l)

end Closure

end EValuesFactorization
