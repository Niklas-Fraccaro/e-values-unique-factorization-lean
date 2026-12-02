import EValuesFactorization.GaussCoefficientRadius

/-! Polynomial degree bounds give one-sided radial control of Gauss radii. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal Topology

namespace EValuesFactorization

variable {K : Type*} [NormedField K]

theorem gaussNNNorm_mono_radius {r s : ℝ≥0} (hrs : r ≤ s) (P : K[X]) :
    gaussNNNorm r P ≤ gaussNNNorm s P := by
  apply Finset.sup_le
  intro i _
  exact (mul_le_mul' le_rfl (pow_le_pow_left₀ (zero_le _) hrs i)).trans
    (gaussNNNorm_coeff_le s P i)

/-- Increasing the radius increases a polynomial's Gauss norm by at most
the radius ratio to the power of its degree. -/
theorem gaussNNNorm_radius_le_degree {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (P : K[X]) :
    gaussNNNorm s P ≤ gaussNNNorm r P * (s / r) ^ P.natDegree := by
  have hScale : 1 ≤ s / r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hrs)
  apply Finset.sup_le
  intro i hi
  have hProduct : r * (s / r) = s := mul_div_cancel₀ _ hr.ne'
  calc
    ‖P.coeff i‖₊ * s ^ i = (‖P.coeff i‖₊ * r ^ i) * (s / r) ^ i := by
      rw [mul_assoc, ← mul_pow, hProduct]
    _ ≤ _ := mul_le_mul' (gaussNNNorm_coeff_le r P i)
      (pow_le_pow_right₀ hScale (le_natDegree_of_mem_supp i hi))

private theorem gaussNNNorm_pos_of_polynomial_ne_zero {r : ℝ≥0}
    (hr : 0 < r) {P : K[X]} (hP : P ≠ 0) : 0 < gaussNNNorm r P :=
  pos_iff_ne_zero.mpr (fun h => hP (eq_zero_of_gaussNNNorm_eq_zero hr h))

variable [IsUltrametricDist K]

/-- The same one-sided bound applies to rational functions using only the numerator's degree,
because the denominator's Gauss norm is nondecreasing. -/
theorem gaussRationalNNNorm_radius_le_numeratorDegree {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s)
    (P Q : K[X]) (hQ : Q ≠ 0) :
    gaussRationalNNNorm (hr.trans_le hrs) (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) ≤
      gaussRationalNNNorm hr (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) *
        (s / r) ^ P.natDegree := by
  simp only [map_div₀, gaussRationalNNNorm_algebraMap, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (gaussNNNorm_pos_of_polynomial_ne_zero (hr.trans_le hrs) hQ)
    (gaussNNNorm_pos_of_polynomial_ne_zero hr hQ)).mpr
  exact mul_le_mul' (gaussNNNorm_radius_le_degree hr hrs P) (gaussNNNorm_mono_radius hrs Q)

section Series

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

/-- A degree bound linear in the coefficient index gives a uniform one-sided
radial bound on the actual capped Gauss series radius. -/
theorem gaussSeriesCappedRadius_lower_bound_of_numeratorDegree
    (P Q : ℕ → F[X]) (hQ : ∀ n, Q n ≠ 0) (D : ℕ)
    (hDegree : ∀ n, (P n).natDegree ≤ D * n) {x y : ℝ} (hxy : x ≤ y) :
    let c (n : ℕ) := algebraMap F[X] (RatFunc F) (P n) / algebraMap F[X] (RatFunc F) (Q n)
    ENNReal.ofReal ((gaussSeriesCappedRadius c x).toReal / Real.exp ((D : ℝ) * (y - x))) ≤
      gaussSeriesCappedRadius c y := by
  let c (n : ℕ) := algebraMap F[X] (RatFunc F) (P n) / algebraMap F[X] (RatFunc F) (Q n)
  let A := Real.exp ((D : ℝ) * (y - x))
  have hA : 1 ≤ A := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy))
  apply gaussSeriesCappedRadius_le_of_coefficientGrowth c hxy hA
  intro n
  let r := (Real.exp x).toNNReal
  let s := (Real.exp y).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (Real.exp_pos _)
  have hrs : r ≤ s := Real.toNNReal_mono (Real.exp_le_exp.mpr hxy)
  have hRatio : ((s / r : ℝ≥0) : ℝ) = Real.exp (y - x) := by
    change (↑((Real.exp y).toNNReal / (Real.exp x).toNNReal) : ℝ) = _
    rw [NNReal.coe_div, Real.coe_toNNReal _ (Real.exp_pos y).le,
      Real.coe_toNNReal _ (Real.exp_pos x).le, Real.exp_sub]
  have hRaw := gaussRationalNNNorm_radius_le_numeratorDegree hr hrs (P n) (Q n) (hQ n)
  have hReal := NNReal.coe_le_coe.mpr hRaw
  rw [NNReal.coe_mul, NNReal.coe_pow, hRatio] at hReal
  apply hReal.trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  change Real.exp (y - x) ^ (P n).natDegree ≤ Real.exp ((D : ℝ) * (y - x)) ^ n
  rw [Real.exp_nat_mul, ← pow_mul]
  exact pow_le_pow_right₀ (Real.one_le_exp (sub_nonneg.mpr hxy)) (hDegree n)

/-- The upper side of the logarithmic radius comparison follows from linear
numerator degrees and solubility at every strict inner ordinary radius. -/
theorem log_ordinary_generic_radius_defect_le_of_numeratorDegree
    (P Q : ℕ → F[X]) (hQ : ∀ n, Q n ≠ 0) (D : ℕ)
    (hDegree : ∀ n, (P n).natDegree ≤ D * n)
    {Rord y : ℝ} (hOrd : 0 < Rord) (hOrdLe : Real.log Rord ≤ y)
    (hSoluble : ∀ x < Real.log Rord,
      gaussSeriesCappedRadius
        (fun n => algebraMap F[X] (RatFunc F) (P n) / algebraMap F[X] (RatFunc F) (Q n)) x =
      ENNReal.ofReal (Real.exp x)) :
    let Rgen := (gaussSeriesCappedRadius
      (fun n => algebraMap F[X] (RatFunc F) (P n) / algebraMap F[X] (RatFunc F) (Q n)) y).toReal
    0 < Rgen ∧ Real.log (Real.exp y / Rgen) ≤ (1 + (D : ℝ)) * Real.log (Real.exp y / Rord) := by
  let c (n : ℕ) := algebraMap F[X] (RatFunc F) (P n) / algebraMap F[X] (RatFunc F) (Q n)
  let Rgen := (gaussSeriesCappedRadius c y).toReal
  have hFinite : gaussSeriesCappedRadius c y ≠ ⊤ := by
    unfold gaussSeriesCappedRadius
    exact ne_of_lt ((min_le_left _ _).trans_lt ENNReal.ofReal_lt_top)
  have hLocal (x : ℝ) (hx : x < Real.log Rord) :
      Real.exp x / Real.exp ((D : ℝ) * (y - x)) ≤ Rgen := by
    have h := gaussSeriesCappedRadius_lower_bound_of_numeratorDegree P Q hQ D hDegree
      (hx.le.trans hOrdLe)
    change ENNReal.ofReal ((gaussSeriesCappedRadius c x).toReal /
      Real.exp ((D : ℝ) * (y - x))) ≤ gaussSeriesCappedRadius c y at h
    rw [hSoluble x hx, ENNReal.toReal_ofReal (Real.exp_pos x).le] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hFinite).mp h
  have hGen : 0 < Rgen :=
    (div_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le
      (hLocal (Real.log Rord - 1) (sub_lt_self _ zero_lt_one))
  have hLocalLog (x : ℝ) (hx : x < Real.log Rord) :
      x - (D : ℝ) * (y - x) ≤ Real.log Rgen := by
    have h := (Real.log_le_log_iff (div_pos (Real.exp_pos _) (Real.exp_pos _)) hGen).mpr (hLocal x hx)
    rwa [Real.log_div (Real.exp_pos x).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hLimit : Real.log Rord - (D : ℝ) * (y - Real.log Rord) ≤ Real.log Rgen := by
    have hC : Continuous (fun x : ℝ => x - (D : ℝ) * (y - x)) := by fun_prop
    have hT : Filter.Tendsto (fun x : ℝ => x - (D : ℝ) * (y - x))
        (𝓝[Set.Iio (Real.log Rord)] (Real.log Rord))
        (𝓝 (Real.log Rord - (D : ℝ) * (y - Real.log Rord))) :=
      hC.continuousAt.continuousWithinAt
    apply le_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (Real.log Rord))] with x hx
    exact hLocalLog x hx
  change 0 < Rgen ∧ Real.log (Real.exp y / Rgen) ≤ _
  refine ⟨hGen, ?_⟩
  rw [Real.log_div (Real.exp_pos y).ne' hGen.ne', Real.log_div (Real.exp_pos y).ne' hOrd.ne',
    Real.log_exp]
  linarith only [hLimit]

end Series
end EValuesFactorization
