import EValuesFactorization.FourierLogBlockRadius

/-! Recovering the ordinary radii of every source logarithmic mode. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries NNReal ENNReal

namespace EValuesFactorization

private theorem coeff_polynomialDifferentialOperator_of_degree {K : Type*} [Field K]
    (P u : K[X]) (d t : ℕ) (hDegree : u.natDegree ≤ d) :
    (polynomialDifferentialOperator P u).coeff t =
      ∑ k ∈ Finset.range (d + 1), P.coeff k * ((t + k).descFactorial k : K) * u.coeff (t + k) := by
  classical
  let term (k : ℕ) := P.coeff k * ((t + k).descFactorial k : K) * u.coeff (t + k)
  rw [polynomialDifferentialOperator_apply, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_smul, Polynomial.coeff_iterate_derivative, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  change ∑ k ∈ P.support, term k = ∑ k ∈ Finset.range (d + 1), term k
  calc
    _ = ∑ k ∈ P.support ∪ Finset.range (d + 1), term k := by
      apply Finset.sum_subset Finset.subset_union_left
      intro k _ hk
      simp [term, Polynomial.not_mem_support_iff.mp hk]
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      have hlt : d < t + k := by simp only [Finset.mem_range] at hk; omega
      simp [term, Polynomial.coeff_eq_zero_of_natDegree_lt (hDegree.trans_lt hlt)]

section Radius

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CharZero K]

private theorem powerSeriesRadius_mk (f : ℕ → K) :
    powerSeriesRadius (PowerSeries.mk f) = (FormalMultilinearSeries.ofScalars K f).radius := by
  change (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (PowerSeries.mk f))).radius = _
  simp only [PowerSeries.coeff_mk]

private theorem powerSeriesRadius_neg (f : K⟦X⟧) : powerSeriesRadius (-f) = powerSeriesRadius f := by
  change (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (-f))).radius =
    (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)).radius
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm, map_neg, norm_neg]

private theorem powerSeriesRadius_mk_sign (f : ℕ → K) :
    powerSeriesRadius (PowerSeries.mk fun n => (-1 : K) ^ n * f n) =
      powerSeriesRadius (PowerSeries.mk f) := by
  rw [powerSeriesRadius_mk, powerSeriesRadius_mk]
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- A common radius of all logarithmic modes of the actual Fourier block
gives the source radii with the exact p-adic factorial factor. -/
theorem le_radius_source_of_fourierLogBlockEquiv (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ))
    (haK : ∀ z : ℤ, (a : K) ≠ (z : K)) (hDen : ¬ p ∣ a.den)
    (s : LaurentSeries (Polynomial K)) (d : ℕ) (hDegree : ∀ n : ℕ, (s.coeff n).natDegree ≤ d)
    (R : ℝ≥0∞) (hR : ∀ t ≤ d, R ≤ powerSeriesRadius (PowerSeries.mk fun n =>
      ((fourierLogBlockEquiv (a : K) haK s).coeff ((n : ℤ) + 1)).coeff t)) :
    ∀ t, (padicFactorialRadius p : ℝ≥0∞) * R ≤
      powerSeriesRadius (PowerSeries.mk fun n => (s.coeff (n : ℤ)).coeff t) := by
  classical
  let P (n : ℕ) := shiftedRisingPochhammer (a : K) n
  let f (t n : ℕ) := (s.coeff (n : ℤ)).coeff t
  let u := fourierLogBlockEquiv (a : K) haK s
  let w (t : ℕ) := PowerSeries.mk fun n => (-1 : K) ^ n * (u.coeff ((n : ℤ) + 1)).coeff t
  let c (t k : ℕ) := ((t + (k + 1)).descFactorial (k + 1) : K)
  let tail (t k : ℕ) := PowerSeries.mk fun n => f (t + (k + 1)) n * ((P n).coeff (k + 1) * c t k)
  let pivot (t : ℕ) := PowerSeries.mk fun n => f t n * (ascPochhammer K n).eval ((a : K) + 1)
  have hExact (t : ℕ) : w t = pivot t + ∑ k ∈ Finset.range d, tail t k := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff K n (w t) = _
    have hCoeff : (u.coeff ((n : ℤ) + 1)).coeff t = (-1 : K) ^ n *
        (∑ k ∈ Finset.range (d + 1),
          (P n).coeff k * ((t + k).descFactorial k : K) * f (t + k) n) := by
      rw [fourierLogBlockEquiv_coeff_natSucc, Polynomial.coeff_smul, smul_eq_mul,
        coeff_polynomialDifferentialOperator_of_degree _ _ d t (hDegree n)]
    simp only [w, pivot, tail, PowerSeries.coeff_mk, map_add, map_sum]
    rw [hCoeff, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
      Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one,
      c, P, shiftedRisingPochhammer_coeff_zero]
    rw [← add_comm]
    congr 1
    · exact mul_comm _ _
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hInduct (k t : ℕ) (ht : d + 1 ≤ t + k) :
      (padicFactorialRadius p : ℝ≥0∞) * R ≤ powerSeriesRadius (PowerSeries.mk (f t)) := by
    induction k generalizing t with
    | zero =>
      have h0 : PowerSeries.mk (f t) = 0 := by
        apply PowerSeries.ext
        intro n
        rw [PowerSeries.coeff_mk, map_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hDegree n).trans_lt (by omega))
      rw [h0, powerSeriesRadius_zero]
      exact le_top
    | succ k ih =>
      by_cases htd : t ≤ d
      · have hTail (j : ℕ) (_ : j ∈ Finset.range d) : R ≤ powerSeriesRadius (tail t j) := by
          have hSource := ih (t + (j + 1)) (by omega)
          have hBound := radius_mul_shiftedRisingPochhammer_coeff_padic p a ha hDen (f (t + (j + 1)))
            (j + 1) (c t j)
          repeat rw [powerSeriesRadius_mk] at hSource ⊢
          have hπ : (padicFactorialRadius p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne'
          exact ((ENNReal.le_div_iff_mul_le (Or.inl hπ) (Or.inl ENNReal.coe_ne_top)).mpr
            (by simpa only [mul_comm] using hSource)).trans hBound
        have hSum := le_powerSeriesRadius_sum (Finset.range d) (tail t) R hTail
        have hw : R ≤ powerSeriesRadius (w t) := (hR t htd).trans_eq (powerSeriesRadius_mk_sign _).symm
        have hPivot : R ≤ powerSeriesRadius (pivot t) := by
          have hDiff := (le_min hw (hSum.trans_eq (powerSeriesRadius_neg _).symm)).trans
            (min_le_powerSeriesRadius_add (w t) (-∑ j ∈ Finset.range d, tail t j))
          rw [hExact, add_neg_cancel_right] at hDiff
          exact hDiff
        rw [powerSeriesRadius_mk, radius_mul_shiftedPochhammer_padic p a ha hDen] at hPivot
        rw [powerSeriesRadius_mk]
        exact (mul_le_mul_left' hPivot _).trans_eq (by
          rw [mul_comm, ENNReal.div_mul_cancel
            (ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne') ENNReal.coe_ne_top])
      · exact ih t (by omega)
  intro t
  exact hInduct (d + 1) t (Nat.le_add_left _ _)

end Radius

end EValuesFactorization
