import NormalizedLogPrefixArithmetic
import WideE.Basic
import WideEIntegralClosed.BroadLaplaceTransfer
import WideEIntegralClosed.RationalBinomialArithmetic

/-! Arithmetic of the factorial-normalized logarithmic Laplace coefficients in Lemma 6. -/

noncomputable section

open Polynomial StrictEUnit WideEIntegralClosed

namespace EValuesFactorization

private theorem shifted_descPochhammer_eq_asc {K : Type*} [Field K] [CharZero K]
    (ρ : K) (n : ℕ) :
    (descPochhammer K n).comp (X + Polynomial.C (ρ + (n : K))) =
      (ascPochhammer K n).comp (X + Polynomial.C (ρ + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hShift : ρ + ((n + 1 : ℕ) : K) = (ρ + 1) + (n : K) := by
      push_cast
      ring
    rw [shifted_descPochhammer_rising_succ, ih, ascPochhammer_succ_right, mul_comp,
      add_comp, X_comp, natCast_comp, ← C_eq_natCast, hShift]
    simp only [map_add, add_assoc]

/-- The operator inverted by factorial-normalized log mixing is the rising Pochhammer
of the shifted derivative, divided by `n!`. On each degree bound the derivative supplies
the nilpotent part of the exponent in the coefficient formula of Lemma 6. -/
theorem factorialLogMixing_rising_inverse {K : Type*} [Field K] [CharZero K]
    (ρ : K) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (n : ℕ) (p : Polynomial K) :
    shiftedPolynomialDifferentialOperator (ρ + 1)
      (Polynomial.C ((n.factorial : K)⁻¹) * ascPochhammer K n)
      (factorialLogMixing ρ n p) = p := by
  simpa only [shiftedPolynomialDifferentialOperator_eq, normalizedFallingSymbol, mul_comp,
    C_comp, shifted_descPochhammer_eq_asc] using factorialLogMixing_falling_inverse ρ hρ n p

private theorem shiftedPolynomialDerivative_coeff_norm_le (a c : ℂ) (hc : c ≠ 0)
    (p q : Polynomial ℂ) (h : shiftedPolynomialDerivative c q = a • p)
    (d : ℕ) (hd : q.natDegree ≤ d) (A B H : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hH : 0 ≤ H) (ha : ‖a / c‖ ≤ A) (hb : ‖c⁻¹‖ ≤ B)
    (hp : ∀ t, ‖p.coeff t‖ ≤ H) (t : ℕ) :
    ‖q.coeff t‖ ≤ A * (1 + B * (d + 1)) ^ (d + 1) * H := by
  let M : ℝ := 1 + B * ((d : ℝ) + 1)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hCoeff (k s : ℕ) (hs : d + 1 ≤ s + k) : ‖q.coeff s‖ ≤ A * H * M ^ k := by
    induction k generalizing s with
    | zero =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      positivity
    | succ k ih =>
      by_cases hsd : s ≤ d
      · have he := congrArg (fun r : Polynomial ℂ => r.coeff s) h
        simp only [shiftedPolynomialDerivative_apply, coeff_add, coeff_derivative, coeff_smul,
          smul_eq_mul] at he
        have hSolve : q.coeff s = (a / c) * p.coeff s - c⁻¹ * (q.coeff (s + 1) * (s + 1 : ℕ)) := by
          calc
            q.coeff s = c⁻¹ * (c * q.coeff s) := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            _ = c⁻¹ * (a * p.coeff s - q.coeff (s + 1) * (s + 1 : ℕ)) := by
              rw [show c * q.coeff s = _ from eq_sub_of_add_eq' he, Nat.cast_succ]
            _ = _ := by rw [div_eq_mul_inv]; ring
        have hNext := ih (s + 1) (by omega)
        have hCast : ((s + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hsd
        rw [hSolve]
        calc
          _ ≤ ‖a / c * p.coeff s‖ + ‖c⁻¹ * (q.coeff (s + 1) * (s + 1 : ℕ))‖ := norm_sub_le _ _
          _ ≤ A * H + B * (A * H * M ^ k * ((d : ℝ) + 1)) := by
            simp only [norm_mul, Complex.norm_natCast]
            exact add_le_add (mul_le_mul ha (hp _) (norm_nonneg _) hA)
              (mul_le_mul hb (mul_le_mul hNext hCast (Nat.cast_nonneg _) (by positivity))
                (by positivity) hB)
          _ ≤ A * H * M ^ k + B * (A * H * M ^ k * ((d : ℝ) + 1)) := by
            apply add_le_add_right
            exact le_mul_of_one_le_right (mul_nonneg hA hH) (one_le_pow₀ hM)
          _ = A * H * M ^ (k + 1) := by rw [pow_succ]; dsimp [M]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
        positivity
  exact (hCoeff (d + 1) t (Nat.le_add_left _ _)).trans_eq (by ring)

private theorem rationalShift_inverse_norm_le (ρ : ℚ) (n : ℕ)
    (h : ρ + (n + 1 : ℕ) ≠ 0) : ‖((ρ : ℂ) + (n + 1 : ℕ))⁻¹‖ ≤ ρ.den := by
  let c : ℂ := (ρ : ℂ) + (n + 1 : ℕ)
  let z : ℤ := ρ.num + (ρ.den : ℤ) * (n + 1 : ℕ)
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast h
  have hden : (ρ.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.den_nz
  have hρ : (ρ : ℂ) * (ρ.den : ℂ) = (ρ.num : ℂ) := by
    apply (eq_div_iff hden).mp
    exact_mod_cast ρ.num_div_den.symm
  have hz : (z : ℂ) = c * (ρ.den : ℂ) := by
    dsimp only [z, c]
    push_cast
    rw [add_mul, hρ, mul_comm ((n : ℂ) + 1)]
  have hzne : z ≠ 0 := by
    intro he
    simpa [he] using (hz.trans_ne (mul_ne_zero hc hden))
  have h1 : 1 ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hzne
  rw [hz, norm_mul, Complex.norm_natCast] at h1
  change ‖c⁻¹‖ ≤ ρ.den
  rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hc)]
  simpa only [mul_comm] using h1

/-- On each bounded logarithmic degree, the factorial-normalized inverse Laplace mixing
has an exponential coefficient bound at the complex place. -/
theorem factorialLogMixing_complex_coeff_bound (ρ : ℚ)
    (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (p : Polynomial ℂ), p.natDegree ≤ d →
      ∀ H : ℝ, 0 ≤ H → (∀ t, ‖p.coeff t‖ ≤ H) →
        ∀ t, ‖(factorialLogMixing (ρ : ℂ) n p).coeff t‖ ≤ C ^ n * H := by
  let B : ℝ := ρ.den
  let A : ℝ := 1 + ‖(ρ : ℂ)‖ * B
  let C : ℝ := A * (1 + B * ((d : ℝ) + 1)) ^ (d + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hB)
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  refine ⟨C, hC, ?_⟩
  intro n p hd H hH hp
  induction n with
  | zero => simpa [factorialLogMixing, logMixingForward] using hp
  | succ n ih =>
    let c : ℂ := (ρ : ℂ) + (n + 1 : ℕ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact_mod_cast hρ n
    have hb : ‖c⁻¹‖ ≤ B := rationalShift_inverse_norm_le ρ n (hρ n)
    have ha : ‖((n + 1 : ℕ) : ℂ) / c‖ ≤ A := by
      rw [show ((n + 1 : ℕ) : ℂ) / c = 1 - (ρ : ℂ) * c⁻¹ by
        rw [show ((n + 1 : ℕ) : ℂ) = c - (ρ : ℂ) by dsimp only [c]; ring,
          sub_div, div_self hc, div_eq_mul_inv]]
      exact (norm_sub_le _ _).trans (by
        rw [norm_one, norm_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) 1)
    let q := factorialLogMixing (ρ : ℂ) (n + 1) p
    have hq : q.natDegree ≤ d := (natDegree_smul_le _ _).trans
      ((logMixingForward_natDegree_le _ _ _).trans hd)
    intro t
    have hbound := shiftedPolynomialDerivative_coeff_norm_le ((n + 1 : ℕ) : ℂ) c hc
      (factorialLogMixing (ρ : ℂ) n p) q (factorialLogMixing_recurrence _ n hc p)
      d hq A B (C ^ n * H) (zero_le_one.trans hA) hB (by positivity) ha hb ih t
    exact hbound.trans_eq (by change C * (C ^ n * H) = _; rw [pow_succ']; ring)

section NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem rationalShift_ne_zero (ρ : ℚ) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0)
    (n : ℕ) : (ρ : K) + (n + 1 : ℕ) ≠ 0 := by
  exact_mod_cast hρ n

/-- The complex coefficient estimate is uniform over all embeddings of the coefficient field. -/
theorem factorialLogMixing_ratCast_conjugate_coeff_bound (ρ : ℚ)
    (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (n : ℕ) (p : Polynomial K), p.natDegree ≤ d →
      ∀ H : ℝ, 0 ≤ H → (∀ t, ‖σ (p.coeff t)‖ ≤ H) →
        ∀ t, ‖σ ((factorialLogMixing (ρ : K) n p).coeff t)‖ ≤ C ^ n * H := by
  obtain ⟨C, hC, hbound⟩ := factorialLogMixing_complex_coeff_bound ρ hρ d
  refine ⟨C, hC, ?_⟩
  intro σ n p hd H hH hp t
  have hMap : (factorialLogMixing (ρ : K) n p).map σ.toRingHom =
      factorialLogMixing (ρ : ℂ) n (p.map σ.toRingHom) := by
    rw [factorialLogMixing, factorialLogMixing, smul_eq_C_mul, smul_eq_C_mul,
      Polynomial.map_mul, map_C, map_natCast,
      logMixingForward_field_map σ.toRingHom _ (rationalShift_ne_zero ρ hρ), map_ratCast]
  change ‖σ.toRingHom ((factorialLogMixing (ρ : K) n p).coeff t)‖ ≤ _
  rw [← coeff_map, hMap]
  exact hbound n _ (natDegree_map_le.trans hd) H hH (fun j => by simpa only [coeff_map] using hp j) t

/-- The shared finite-log mixing denominator estimate applies to a whole family of rational
exponents, with the exponent-binomial arithmetic supplied by rationality. -/
theorem factorialLogMixing_rational_shared_denominators {ι : Type*} [Fintype ι]
    (ρ : ι → ℚ) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ Q : ℕ, 0 < Q ∧ (Q : ℝ) ≤ C ^ (N + 1) ∧
      ∀ i, (∀ n : ℕ, ρ i + (n + 1 : ℕ) ≠ 0) → ∀ n ≤ N, ∀ j ≤ d, ∀ t,
        IsIntegral ℤ ((Q : K) * (factorialLogMixing (ρ i : K) n (X ^ j)).coeff t) := by
  let r : ι → K := fun i => (ρ i : K)
  have hr : JointBinomialPrefixDenominators r :=
    finite_binomialPrefixDenominators r (fun i => binomialPrefixDenominators_ratCast (ρ i))
  obtain ⟨C, hC, hprefix⟩ := factorialLogMixing_shared_matrix_bound r hr d
  refine ⟨C, hC, fun N => ?_⟩
  obtain ⟨Q, hQ, hQb, hQi⟩ := hprefix N
  exact ⟨Q, hQ, hQb, fun i hi => hQi i (rationalShift_ne_zero (ρ i) hi)⟩

private theorem factorialLogMixing_rational_denominators (ρ : ℚ)
    (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ Q : ℕ, 0 < Q ∧ (Q : ℝ) ≤ C ^ (N + 1) ∧
      ∀ n ≤ N, ∀ j ≤ d, ∀ t,
        IsIntegral ℤ ((Q : K) * (factorialLogMixing (ρ : K) n (X ^ j)).coeff t) := by
  obtain ⟨C, hC, hprefix⟩ := factorialLogMixing_rational_shared_denominators (K := K)
    (fun _ : Unit => ρ) d
  refine ⟨C, hC, fun N => ?_⟩
  obtain ⟨Q, hQ, hQb, hQi⟩ := hprefix N
  exact ⟨Q, hQ, hQb, hQi () hρ⟩

/-- Exponential input prefix denominators transfer to the factorial-normalized output for
every bounded logarithmic degree and rational exponent with nonzero shifted factors. -/
theorem rationalLogLaplace_strict_prefix (ρ : ℚ) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0)
    (u : LaurentSeries (Polynomial K)) (d : ℕ)
    (hd : ∀ n : ℕ, (u.coeff ((n : ℤ) + 1)).natDegree ≤ d)
    (hu : LogSeriesPrefixArithmetic u) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ A ^ (N + 1) ∧
      ∀ n ≤ N, ∀ t, IsIntegral ℤ ((D : K) * (n.factorial : K) *
        ((generalizedLogLaplaceSeries (ρ : K) (rationalShift_ne_zero ρ hρ) u).coeff (n : ℤ)).coeff t) :=
  normalizedLogLaplace_prefix_transfer (ρ : K) (rationalShift_ne_zero ρ hρ) u d hd hu
    (factorialLogMixing_rational_denominators ρ hρ d)

/-- Subfactorial input prefix denominators transfer to the factorial-normalized output for
every bounded logarithmic degree and rational exponent with nonzero shifted factors. -/
theorem rationalLogLaplace_wide_prefix (ρ : ℚ) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0)
    (u : LaurentSeries (Polynomial K)) (d : ℕ)
    (hd : ∀ n : ℕ, (u.coeff ((n : ℤ) + 1)).natDegree ≤ d)
    (hu : HasSubfactorialPrefixDenominators fun N D =>
      ∀ m ≤ N, ∀ t, IsIntegral ℤ ((D : K) * (u.coeff (m : ℤ)).coeff t)) :
    HasSubfactorialPrefixDenominators fun N D =>
      ∀ n ≤ N, ∀ t, IsIntegral ℤ ((D : K) * (n.factorial : K) *
        ((generalizedLogLaplaceSeries (ρ : K) (rationalShift_ne_zero ρ hρ) u).coeff (n : ℤ)).coeff t) :=
  generalizedLogLaplace_hasSubfactorialDenominators (ρ : K) (rationalShift_ne_zero ρ hρ) u d hd hu
    (factorialLogMixing_rational_denominators ρ hρ d)

/-- A fixed log coefficient, in the factorial normalization of E-functions. -/
def factorialLogLaplaceCoefficients (ρ : ℚ) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0)
    (u : LaurentSeries (Polynomial K)) (t : ℕ) (n : ℕ) : K :=
  (n.factorial : K) *
    ((generalizedLogLaplaceSeries (ρ : K) (rationalShift_ne_zero ρ hρ) u).coeff (n : ℤ)).coeff t

/-- Uniform conjugate coefficient growth under logarithmic Laplace recovery. -/
theorem rationalLogLaplace_conjugate_coeff_bound (ρ : ℚ) (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0)
    (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : LaurentSeries (Polynomial K)) (σ : K →ₐ[ℚ] ℂ) (n : ℕ),
      (u.coeff ((n : ℤ) + 1)).natDegree ≤ d → ∀ H : ℝ, 0 ≤ H →
      (∀ j, ‖σ ((u.coeff ((n : ℤ) + 1)).coeff j)‖ ≤ H) →
      ∀ t, ‖σ (factorialLogLaplaceCoefficients ρ hρ u t n)‖ ≤ C ^ n * H := by
  obtain ⟨C, hC, hbound⟩ := factorialLogMixing_ratCast_conjugate_coeff_bound (K := K) ρ hρ d
  refine ⟨C, hC, ?_⟩
  intro u σ n hd H hH hp t
  have he := congrArg (fun p : Polynomial K => p.coeff t)
    (generalizedLogLaplaceSeries_factorial_log_coefficient (ρ : K) (rationalShift_ne_zero ρ hρ) u n)
  simp only [coeff_smul, smul_eq_mul] at he
  rw [factorialLogLaplaceCoefficients, he, map_mul, norm_mul, map_pow, map_neg, map_one,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hbound σ n _ hd H hH hp t

private theorem integral_of_laplaceCoeff_map (ι : K →ₐ[ℚ] AlgebraicComplex)
    (D : ℕ) (x : K) (h : IsIntegral ℤ ((D : K) * x)) :
    IsIntegral ℤ ((D : ℂ) * (ι x : ℂ)) := by
  let σ : K →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val.comp ι
  simpa only [RingHom.toIntAlgHom_apply, map_mul, map_natCast, σ, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.comp_apply] using h.map σ.toRingHom.toIntAlgHom

/-- Rational-exponent Laplace recovery carries strict G-coefficient bounds to the
strict arithmetic predicate used for E-functions, at every logarithmic degree. -/
theorem rationalLogLaplace_hasStrictEArithmetic (ρ : ℚ)
    (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (u : LaurentSeries (Polynomial K)) (d : ℕ)
    (hd : ∀ n : ℕ, (u.coeff ((n : ℤ) + 1)).natDegree ≤ d)
    (hu : LogSeriesPrefixArithmetic u)
    (hconj : ∃ G : ℝ, 1 ≤ G ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (m j : ℕ),
      ‖σ ((u.coeff (m : ℤ)).coeff j)‖ ≤ G ^ (m + 1))
    (ι : K →ₐ[ℚ] AlgebraicComplex) (t : ℕ) :
    HasStrictEArithmetic (fun n => ι (factorialLogLaplaceCoefficients ρ hρ u t n)) := by
  obtain ⟨A, hA, hden⟩ := rationalLogLaplace_strict_prefix ρ hρ u d hd hu
  obtain ⟨C, hC, hMix⟩ := rationalLogLaplace_conjugate_coeff_bound (K := K) ρ hρ d
  obtain ⟨G, hG, hconj⟩ := hconj
  let B : ℝ := C * G ^ 2
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hG)
  choose D hD hDsize hDint using hden
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_, D, hD, ?_, ?_⟩
  · intro τ n
    let σ := τ.comp ι
    have h := hMix u σ n (hd n) (G ^ (n + 2)) (by positivity) (fun j => by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using hconj σ (n + 1) j) t
    refine h.trans ((?_ : C ^ n * G ^ (n + 2) ≤ B ^ (n + 1)).trans
      (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_right _ _) _))
    dsimp only [B]
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ hC (Nat.le_succ n))
      (pow_le_pow_right₀ hG (by omega)) (by positivity) (by positivity)
  · intro N
    exact (hDsize N).trans (pow_le_pow_left₀ (zero_le_one.trans hA) (le_max_left _ _) _)
  · intro N n hn
    apply integral_of_laplaceCoeff_map ι
    simpa only [factorialLogLaplaceCoefficients, mul_assoc] using hDint N n hn t

/-- Rational-exponent Laplace recovery carries broad G-coefficient bounds to the
broad arithmetic predicate used for E-functions, at every logarithmic degree. -/
theorem rationalLogLaplace_hasWideEArithmetic (ρ : ℚ)
    (hρ : ∀ n : ℕ, ρ + (n + 1 : ℕ) ≠ 0) (u : LaurentSeries (Polynomial K)) (d : ℕ)
    (hd : ∀ n : ℕ, (u.coeff ((n : ℤ) + 1)).natDegree ≤ d)
    (hu : HasSubfactorialPrefixDenominators fun N D =>
      ∀ m ≤ N, ∀ t, IsIntegral ℤ ((D : K) * (u.coeff (m : ℤ)).coeff t))
    (hconj : ∀ ε : ℝ, 0 < ε → ∃ G : ℝ, 1 ≤ G ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (m j : ℕ),
      ‖σ ((u.coeff (m : ℤ)).coeff j)‖ ≤ G * (m.factorial : ℝ) ^ ε)
    (ι : K →ₐ[ℚ] AlgebraicComplex) (t : ℕ) :
    WideE.HasWideEArithmetic (fun n => ι (factorialLogLaplaceCoefficients ρ hρ u t n)) := by
  have hden := rationalLogLaplace_wide_prefix ρ hρ u d hd hu
  obtain ⟨C, hC, hMix⟩ := rationalLogLaplace_conjugate_coeff_bound (K := K) ρ hρ d
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, hA, hden⟩ := hden ε hε
  obtain ⟨G, hG, hconj⟩ := hconj η hη
  let B : ℝ := (2 : ℝ) ^ η
  have hB : 1 ≤ B := Real.one_le_rpow (by norm_num) hη.le
  obtain ⟨H, hH, hGeom⟩ := WideE.exists_exp_pow_le_factorial_rpow (C * B) η
    (one_le_mul_of_one_le_of_one_le hC hB) hη
  have hGH : 1 ≤ G * H := one_le_mul_of_one_le_of_one_le hG hH
  choose D hD hDsize hDint using hden
  refine ⟨max A (G * H), hA.trans (le_max_left _ _), ?_, D, hD, ?_, ?_⟩
  · intro τ n
    let σ := τ.comp ι
    have h := hMix u σ n (hd n) (G * ((n + 1).factorial : ℝ) ^ η) (by positivity) (fun j => by
      simpa only [Nat.cast_add, Nat.cast_one] using hconj σ (n + 1) j) t
    have hShift : ((n + 1).factorial : ℝ) ^ η ≤ B ^ n * (n.factorial : ℝ) ^ η := by
      have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt (show n < 2 ^ n from Nat.lt_two_pow_self)
      rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow (by positivity) hpow hη.le).trans_eq (by
        dsimp only [B]
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm])
    have hFac : (n.factorial : ℝ) ^ η * (n.factorial : ℝ) ^ η = (n.factorial : ℝ) ^ ε := by
      rw [← Real.rpow_add (by positivity), add_halves ε]
    refine h.trans ?_
    calc
      _ ≤ C ^ n * (G * (B ^ n * (n.factorial : ℝ) ^ η)) := by gcongr
      _ = G * ((C * B) ^ n * (n.factorial : ℝ) ^ η) := by rw [mul_pow]; ring
      _ ≤ G * ((H * (n.factorial : ℝ) ^ η) * (n.factorial : ℝ) ^ η) := by
        gcongr
        exact hGeom n
      _ = (G * H) * (n.factorial : ℝ) ^ ε := by rw [← hFac]; ring
      _ ≤ max A (G * H) * (n.factorial : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · intro N
    exact (hDsize N).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N n hn
    apply integral_of_laplaceCoeff_map ι
    simpa only [factorialLogLaplaceCoefficients, mul_assoc] using hDint N n hn t

end NumberField

end EValuesFactorization
