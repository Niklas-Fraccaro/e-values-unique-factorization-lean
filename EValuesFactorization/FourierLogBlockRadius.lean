import EValuesFactorization.FourierLogBlockEquiv
import EValuesFactorization.LaplaceCoefficientArithmetic
import EValuesFactorization.LaurentRegularSingularRadius

/-! The ordinary radius of the actual Fourier transform of a logarithmic block. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal NNReal

namespace EValuesFactorization

section PositiveCoefficients

variable {K : Type*} [Field K] [CharZero K]

local notation "L" => LaurentSeries (Polynomial K)

private theorem shiftedRisingPochhammer_logMixingForward (a : K)
    (ha : ∀ n : ℕ, a + (n + 1 : ℕ) ≠ 0) (n : ℕ) (f : Polynomial K) :
    polynomialDifferentialOperator (shiftedRisingPochhammer a n) (logMixingForward a n f) = f := by
  have h := factorialLogMixing_rising_inverse a ha n f
  rw [shiftedPolynomialDifferentialOperator_eq, mul_comp, C_comp, ← shiftedRisingPochhammer,
    polynomialDifferentialOperator_mul, factorialLogMixing, map_smul] at h
  simp only [polynomialDifferentialOperator, Polynomial.aeval_C, Module.algebraMap_end_apply] at h
  change ((n.factorial : K)⁻¹) • ((n.factorial : K) •
    polynomialDifferentialOperator (shiftedRisingPochhammer a n) (logMixingForward a n f)) = f at h
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul] at h

/-- In the actual inverse Laplace map, the input mode `n` supplies the positive output
mode `n+1` through the signed rising Pochhammer of the log derivative. -/
theorem fourierLogBlockEquiv_coeff_natSucc (a : K) (ha : ∀ z : ℤ, a ≠ (z : K))
    (s : L) (n : ℕ) :
    (fourierLogBlockEquiv a ha s).coeff ((n : ℤ) + 1) =
      (-1 : K) ^ n • polynomialDifferentialOperator (shiftedRisingPochhammer a n) (s.coeff n) := by
  let t := fourierLogBlockEquiv a ha s
  have h := congrArg (fun g : L => g.coeff (n : ℤ)) (fourierLogBlockEquiv_laplace a ha s)
  dsimp only at h
  rw [generalizedLogLaplaceSeries_coeff, zpow_natCast] at h
  change (-1 : K) ^ n • logMixingForward a n (t.coeff ((n : ℤ) + 1)) = s.coeff n at h
  rw [← h, map_smul, shiftedRisingPochhammer_logMixingForward a
    (logMixing_noninteger_forward_nonzero a ha), smul_smul, ← mul_pow]
  simp
  rfl

/-- Inverting the Laplace transform commutes with extension of the coefficient field. -/
theorem fourierLogBlockEquiv_field_map {F : Type*} [Field F] [CharZero F]
    (φ : K →+* F) (a : K) (ha : ∀ z : ℤ, a ≠ (z : K))
    (haF : ∀ z : ℤ, φ a ≠ (z : F)) (s : L) :
    logCoefficientFieldMap φ (fourierLogBlockEquiv a ha s) =
      fourierLogBlockEquiv (φ a) haF (logCoefficientFieldMap φ s) := by
  apply (fourierLogBlockEquiv (φ a) haF).symm.injective
  change generalizedLogLaplaceSeries (φ a) (logMixing_noninteger_forward_nonzero (φ a) haF)
      (logCoefficientFieldMap φ (fourierLogBlockEquiv a ha s)) =
    generalizedLogLaplaceSeries (φ a) (logMixing_noninteger_forward_nonzero (φ a) haF)
      (fourierLogBlockEquiv (φ a) haF (logCoefficientFieldMap φ s))
  rw [← generalizedLogLaplaceSeries_field_map φ a (logMixing_noninteger_forward_nonzero a ha),
    fourierLogBlockEquiv_laplace, fourierLogBlockEquiv_laplace]

omit [CharZero K] in
private theorem polynomialDifferentialOperator_coeff_zero (P f : Polynomial K) (d : ℕ)
    (hf : f.natDegree ≤ d) :
    (polynomialDifferentialOperator P f).coeff 0 =
      ∑ k ∈ Finset.range (d + 1), f.coeff k * (P.coeff k * (k.factorial : K)) := by
  classical
  rw [polynomialDifferentialOperator_apply, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, smul_eq_mul]
  let g (k : ℕ) := f.coeff k * (P.coeff k * (k.factorial : K))
  have hg (k : ℕ) : P.coeff k * ((k.factorial : K) * f.coeff k) = g k := by
    dsimp only [g]
    ring
  simp_rw [hg]
  let S := P.support ∪ Finset.range (d + 1)
  have hSupport : (∑ k ∈ P.support, g k) = ∑ k ∈ S, g k := by
    apply Finset.sum_subset Finset.subset_union_left
    intro k _ hk
    simp [g, Polynomial.not_mem_support_iff.mp hk]
  rw [hSupport]
  symm
  apply Finset.sum_subset Finset.subset_union_right
  intro k _ hk
  have hd : d < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
  simp [g, Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hd)]

/-- The log-free Fourier coefficient from the bounded source log jet in mode `n`. -/
theorem fourierLogBlockEquiv_logfree_coeff_natSucc
    (a : K) (ha : ∀ z : ℤ, a ≠ (z : K)) (s : L) (n d : ℕ) (hDegree : (s.coeff n).natDegree ≤ d) :
    ((fourierLogBlockEquiv a ha s).coeff ((n : ℤ) + 1)).coeff 0 =
      (-1 : K) ^ n * ∑ k ∈ Finset.range (d + 1),
        (s.coeff n).coeff k * ((shiftedRisingPochhammer a n).coeff k * (k.factorial : K)) := by
  rw [fourierLogBlockEquiv_coeff_natSucc, Polynomial.coeff_smul, smul_eq_mul,
    polynomialDifferentialOperator_coeff_zero _ _ d hDegree]

end PositiveCoefficients

section Radius

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K]

local notation "L" => LaurentSeries (Polynomial K)

omit [IsUltrametricDist K] [CharZero K] in
private theorem radius_sign_coeff (f : ℕ → K) :
    (FormalMultilinearSeries.ofScalars K (fun n => (-1 : K) ^ n * f n)).radius =
      (FormalMultilinearSeries.ofScalars K f).radius := by
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]

/-- The log-free ordinary radius of the actual Fourier block is bounded below
by the common ordinary radius of the source log coefficients divided by the
`p`-adic factorial radius. -/
theorem le_radius_fourierLogBlockEquiv_logfree (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ))
    (haK : ∀ z : ℤ, (a : K) ≠ (z : K)) (hDen : ¬ p ∣ a.den)
    (s : L) (d : ℕ) (hDegree : ∀ n : ℕ, (s.coeff n).natDegree ≤ d)
    (r : ℝ≥0∞) (hr : ∀ k ≤ d,
      r ≤ powerSeriesRadius (laurentPowerTail (s.map (Polynomial.lcoeff K k)) 0)) :
    r / (padicFactorialRadius p : ℝ≥0∞) ≤
      powerSeriesRadius (laurentPowerTail ((fourierLogBlockEquiv (a : K) haK s).map
        (Polynomial.lcoeff K 0)) 0) := by
  let t := (fourierLogBlockEquiv (a : K) haK s).map (Polynomial.lcoeff K 0)
  rw [powerSeriesRadius_laurentPowerTail t 0 1]
  let summand (k : ℕ) : K⟦X⟧ := PowerSeries.mk fun n =>
    ((s.coeff n).coeff k) * ((shiftedRisingPochhammer (a : K) n).coeff k * (k.factorial : K))
  have hSum (n : ℕ) : PowerSeries.coeff K n (laurentPowerTail t 1) =
      (-1 : K) ^ n * PowerSeries.coeff K n (∑ k ∈ Finset.range (d + 1), summand k) := by
    simp only [laurentPowerTail, PowerSeries.coeff_mk, t, HahnSeries.map_coeff,
      Polynomial.lcoeff_apply, map_sum, summand]
    rw [add_comm 1, fourierLogBlockEquiv_logfree_coeff_natSucc _ _ _ n d (hDegree n)]
  have he : powerSeriesRadius (laurentPowerTail t 1) =
      powerSeriesRadius (∑ k ∈ Finset.range (d + 1), summand k) := by
    change (FormalMultilinearSeries.ofScalars K
      (fun n => PowerSeries.coeff K n (laurentPowerTail t 1))).radius =
      (FormalMultilinearSeries.ofScalars K
        (fun n => PowerSeries.coeff K n (∑ k ∈ Finset.range (d + 1), summand k))).radius
    simp_rw [hSum]
    exact radius_sign_coeff _
  rw [he]
  apply le_powerSeriesRadius_sum
  intro k hk
  have hSource := hr k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  change r ≤ (FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (laurentPowerTail (s.map (Polynomial.lcoeff K k)) 0))).radius
    at hSource
  simp only [laurentPowerTail, PowerSeries.coeff_mk, zero_add, HahnSeries.map_coeff,
    Polynomial.lcoeff_apply] at hSource
  have hTerm := radius_mul_shiftedRisingPochhammer_coeff_padic p a ha hDen
    (fun n => (s.coeff n).coeff k) k (k.factorial : K)
  change _ ≤ (FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (summand k))).radius
  simpa only [summand, PowerSeries.coeff_mk] using
    (ENNReal.div_le_div_right hSource (padicFactorialRadius p : ℝ≥0∞)).trans hTerm

end Radius

end EValuesFactorization
