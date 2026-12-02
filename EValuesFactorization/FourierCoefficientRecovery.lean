import DiagonalCompositeLogNormalization
import WideE.Arithmetic
import WideEIntegralClosed.RationalBinomialArithmetic

/-! Arithmetic recovery of the scalar coefficients of a Fourier exponent class. -/

noncomputable section

namespace EValuesFactorization

open Polynomial StrictEUnit

/-- The multiplier returning a Fourier coefficient to factorial normalization. -/
def fourierRecoveryMultiplier (a : ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) / (ascPochhammer ℚ n).eval (a + 1)

theorem fourierRecoveryMultiplier_eq_inverse_choose (a : ℚ) (n : ℕ) :
    fourierRecoveryMultiplier a n = (Ring.choose (a + (n : ℚ)) n)⁻¹ := by
  rw [field_choose_eq_descPochhammer_div, descPochhammer_eval_eq_ascPochhammer,
    add_sub_cancel_right, inv_div]
  rfl

theorem fourierRecoveryMultiplier_succ (a : ℚ) (n : ℕ) :
    fourierRecoveryMultiplier a (n + 1) =
      fourierRecoveryMultiplier a n * ((↑(n + 1) : ℚ) / (a + ↑(n + 1))) := by
  unfold fourierRecoveryMultiplier
  rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval, div_mul_div_comm, Nat.cast_succ]
  congr 1 <;> ring

private theorem add_nat_ne_zero_of_noninteger (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) :
    a + (n : ℚ) ≠ 0 := by
  intro h
  apply ha (-(n : ℤ))
  rw [Int.cast_neg, Int.cast_natCast]
  exact eq_neg_of_add_eq_zero_left h

private theorem norm_rat_add_nat_mul_den_lower_bound (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) :
    (1 : ℝ) ≤ ‖(a : ℂ) + (n : ℂ)‖ * (a.den : ℝ) := by
  let v : ℤ := a.num + (n : ℤ) * (a.den : ℤ)
  have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have haScale : a * (a.den : ℚ) = (a.num : ℚ) :=
    ((div_eq_iff hden).mp a.num_div_den).symm
  have hScale : (a + (n : ℚ)) * (a.den : ℚ) = (v : ℚ) := by
    simp only [v, add_mul, haScale, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have hv : v ≠ 0 := by
    intro h
    have hz : (v : ℚ) = 0 := by simp [h]
    exact mul_ne_zero (add_nat_ne_zero_of_noninteger a ha n) hden (hScale.trans hz)
  have hComplex : ((a : ℂ) + (n : ℂ)) * (a.den : ℂ) = (v : ℂ) := by
    exact_mod_cast hScale
  rw [← Complex.norm_natCast, ← norm_mul, hComplex, Complex.norm_intCast,
    ← Int.cast_abs, ← Int.cast_natAbs]
  have hvPos : 1 ≤ v.natAbs := Int.natAbs_pos.mpr hv
  exact_mod_cast hvPos

private theorem norm_ratio_le (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) :
    ‖(n : ℂ) / ((a : ℂ) + (n : ℂ))‖ ≤ 1 + ‖(a : ℂ)‖ * (a.den : ℝ) := by
  have hl := norm_rat_add_nat_mul_den_lower_bound a ha n
  have hpos : 0 < ‖(a : ℂ) + (n : ℂ)‖ := by
    apply norm_pos_iff.mpr
    exact_mod_cast add_nat_ne_zero_of_noninteger a ha n
  rw [norm_div]
  apply (div_le_iff₀ hpos).mpr
  calc
    ‖(n : ℂ)‖ = ‖((a : ℂ) + (n : ℂ)) - (a : ℂ)‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖(a : ℂ) + (n : ℂ)‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(a : ℂ) + (n : ℂ)‖ + ‖(a : ℂ)‖ * (‖(a : ℂ) + (n : ℂ)‖ * (a.den : ℝ)) :=
      add_le_add_left (le_mul_of_one_le_right (norm_nonneg _) hl) _
    _ = (1 + ‖(a : ℂ)‖ * (a.den : ℝ)) * ‖(a : ℂ) + (n : ℂ)‖ := by ring

/-- For nonintegral rational exponents, the scalar Fourier recovery
multipliers have a uniform archimedean geometric bound. -/
theorem fourierRecoveryMultiplier_norm_le (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) :
    ‖(fourierRecoveryMultiplier a n : ℂ)‖ ≤ (1 + ‖(a : ℂ)‖ * (a.den : ℝ)) ^ n := by
  let C := 1 + ‖(a : ℂ)‖ * (a.den : ℝ)
  change ‖(fourierRecoveryMultiplier a n : ℂ)‖ ≤ C ^ n
  induction n with
  | zero => simp [fourierRecoveryMultiplier]
  | succ n ih =>
    rw [fourierRecoveryMultiplier_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
      Rat.cast_natCast, norm_mul, pow_succ]
    exact mul_le_mul ih (norm_ratio_le a ha (n + 1)) (norm_nonneg _) (by positivity)

/-- The recovery multiplier has a common exponential denominator through
each finite prefix, in addition to geometric bounds at every embedding. -/
theorem fourierRecoveryMultiplier_strict (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) :
    HasStrictEArithmetic (fun n => (fourierRecoveryMultiplier a n : AlgebraicComplex)) := by
  let G := 1 + ‖(a : ℂ)‖ * (a.den : ℝ)
  have hG : 1 ≤ G := le_add_of_nonneg_right (by positivity)
  obtain ⟨B, hB, hDen⟩ := diagonalBinomial_shared_inverse a
    (WideEIntegralClosed.binomialPrefixDenominators_ratCast (K := ℚ) a)
  choose d hd hbound hint using hDen
  let C := max G B
  have hC : 1 ≤ C := hG.trans (le_max_left _ _)
  refine ⟨C, hC, ?_, d, hd, ?_, ?_⟩
  · intro σ n
    rw [map_ratCast]
    exact (fourierRecoveryMultiplier_norm_le a ha n).trans
      ((pow_le_pow_left₀ (zero_le_one.trans hG) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ hC (Nat.le_succ _)))
  · intro n
    exact (hbound n).trans (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_right _ _) _)
  · intro n j hj
    have hRat : IsIntegral ℤ ((d n : ℚ) * fourierRecoveryMultiplier a j) := by
      rw [fourierRecoveryMultiplier_eq_inverse_choose]
      exact hint n j hj (diagonal_choose_nonzero_of_noninteger a ha j)
    have hComplex := hRat.map (Rat.castHom ℂ).toIntAlgHom
    simpa only [RingHom.toIntAlgHom_apply, map_mul, map_natCast, map_ratCast] using hComplex

/-- Scalar inverse Fourier normalization preserves the strict arithmetic bounds. -/
theorem strict_arithmetic_fourierCoefficientRecovery (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) {b : ℕ → AlgebraicComplex} (hb : HasStrictEArithmetic b) :
    HasStrictEArithmetic (fun n => b n * (fourierRecoveryMultiplier a n : AlgebraicComplex)) :=
  strictEArithmetic_mul hb (fourierRecoveryMultiplier_strict a ha)

/-- The same scalar inverse Fourier normalization preserves broad arithmetic bounds. -/
theorem broad_arithmetic_fourierCoefficientRecovery (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) {b : ℕ → AlgebraicComplex} (hb : WideE.HasWideEArithmetic b) :
    WideE.HasWideEArithmetic (fun n => b n * (fourierRecoveryMultiplier a n : AlgebraicComplex)) :=
  hb.mul_pointwise (WideE.hasWideEArithmetic_of_strict (fourierRecoveryMultiplier_strict a ha))

section ExactProjection

variable (K : Type*) [Field K] [CharZero K]

theorem ratCast_fourierRecoveryMultiplier (a : ℚ) (n : ℕ) :
    (fourierRecoveryMultiplier a n : K) =
      (n.factorial : K) / (ascPochhammer K n).eval ((a : K) + 1) := by
  let φ := Rat.castHom K
  have hEval : φ ((ascPochhammer ℚ n).eval (a + 1)) =
      (ascPochhammer K n).eval ((a : K) + 1) := by
    rw [← Polynomial.eval₂_at_apply φ, ← Polynomial.eval_map, ascPochhammer_map, map_add, map_one]
    rfl
  change φ ((n.factorial : ℚ) / (ascPochhammer ℚ n).eval (a + 1)) = _
  rw [map_div₀, map_natCast, hEval]

private theorem ratCast_noninteger (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) :
    ∀ z : ℤ, (a : K) ≠ (z : K) := by
  intro z h
  exact ha z ((Rat.cast_injective : Function.Injective ((↑) : ℚ → K)) (by simpa using h))

/-- Recovering a Fourier coefficient gives exactly the factorial-normalized
coefficient of its untransformed scalar series. -/
theorem fourierCoefficientRecovery_eq_factorial_mul (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (n : ℕ) (b : K) :
    (b * (ascPochhammer K n).eval ((a : K) + 1)) * (fourierRecoveryMultiplier a n : K) =
      (n.factorial : K) * b := by
  have hChoose := diagonal_choose_nonzero_of_noninteger (a : K) (ratCast_noninteger K a ha) n
  rw [field_choose_eq_descPochhammer_div, descPochhammer_eval_eq_ascPochhammer,
    add_sub_cancel_right] at hChoose
  have hP : (ascPochhammer K n).eval ((a : K) + 1) ≠ 0 := by
    intro h
    exact hChoose (by rw [h, zero_div])
  rw [ratCast_fourierRecoveryMultiplier]
  field_simp
  ring

/-- The Fourier symbol acts on a polynomial in the logarithm with its
factorial normalization included. -/
def fourierNormalizedLogOperator (a : ℚ) (n : ℕ) : Module.End K (Polynomial K) :=
  shiftedPolynomialDifferentialOperator ((a : K) + (n : K)) (normalizedFallingSymbol n)

/-- The falling-symbol presentation is the normalized rising Pochhammer
operator from the Fourier formula. -/
theorem fourierNormalizedLogOperator_eq (a : ℚ) (n : ℕ) :
    fourierNormalizedLogOperator K a n = polynomialDifferentialOperator
      (Polynomial.C ((n.factorial : K)⁻¹) *
        (ascPochhammer K n).comp (Polynomial.X + Polynomial.C ((a : K) + 1))) := by
  rw [fourierNormalizedLogOperator, shiftedPolynomialDifferentialOperator_eq]
  congr 1
  apply Polynomial.funext
  intro x
  simp only [normalizedFallingSymbol, eval_comp, eval_mul, eval_C, eval_add, eval_X,
    descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

end ExactProjection

/-- Through each finite cutoff, one exponential integer multiplier clears
the inverse Fourier action on every coefficient of a fixed bounded-log block. -/
theorem fourierBoundedLog_denominatorRecovery {K : Type*} [Field K] [NumberField K]
    (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ e : ℕ, 0 < e ∧ (e : ℝ) ≤ C ^ (N + 1) ∧
      ∀ (n : ℕ), n ≤ N → ∀ (Z : K) (f : Polynomial K), f.natDegree ≤ d →
        (∀ j, IsIntegral ℤ (Z * (fourierNormalizedLogOperator K a n f).coeff j)) →
        ∀ j, IsIntegral ℤ ((e : K) * Z * f.coeff j) := by
  let rho : Bool → K := fun b => if b then (a : K) else 0
  have hRho : JointBinomialPrefixDenominators rho := by
    apply finite_binomialPrefixDenominators
    intro b
    cases b
    · simpa only [rho, Bool.false_eq_true, if_false, Rat.cast_zero] using
        WideEIntegralClosed.binomialPrefixDenominators_ratCast (K := K) 0
    · simpa only [rho, if_true] using WideEIntegralClosed.binomialPrefixDenominators_ratCast (K := K) a
  obtain ⟨C, hC, hRecovery⟩ := fallingComposite_diagonal_shared_log_normalization rho hRho 1 d
  refine ⟨C, hC, fun N => ?_⟩
  obtain ⟨e, he, heBound, hAll⟩ := hRecovery N
  refine ⟨e, he, heBound, fun n hn Z f hf hForward => ?_⟩
  let u : Fin 1 → Bool := fun _ => false
  have hSymbol : fallingCompositeSymbol rho u (fun _ => n) = normalizedFallingSymbol n := by
    simp [fallingCompositeSymbol, rho, u]
  have hPivot : (fallingCompositeSymbol rho u (fun _ => n)).eval (rho true + (n : K)) ≠ 0 := by
    rw [hSymbol]
    simpa [rho, normalizedFallingSymbol_eval] using
      diagonal_choose_nonzero_of_noninteger (a : K) (ratCast_noninteger K a ha) n
  apply hAll u true n hn hPivot Z f hf
  simpa [hSymbol, rho, fourierNormalizedLogOperator] using hForward

end EValuesFactorization
