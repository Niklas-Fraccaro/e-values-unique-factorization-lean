import EValuesFactorization.PadicRationalNonLiouville
import EValuesFactorization.PadicShiftedPochhammer
import EValuesFactorization.PowerSeriesGaugeRadius
import Mathlib.Analysis.Normed.Group.Bounded

/-! The ordinary Fourier radius bound for a rational exponent with a nilpotent part. -/

noncomputable section

open Filter Polynomial
open scoped ENNReal NNReal PowerSeries Topology

namespace EValuesFactorization

/-- The rising Pochhammer of the shifted variable. Its first coefficients are the
Taylor coefficients evaluated on the nilpotent part of the exponent matrix. -/
def shiftedRisingPochhammer {K : Type*} [Field K] (a : K) (n : ℕ) : K[X] :=
  (ascPochhammer K n).comp (X + Polynomial.C (a + 1))

@[simp] theorem shiftedRisingPochhammer_coeff_zero {K : Type*} [Field K] (a : K) (n : ℕ) :
    (shiftedRisingPochhammer a n).coeff 0 = (ascPochhammer K n).eval (a + 1) := by
  rw [coeff_zero_eq_eval_zero, shiftedRisingPochhammer, eval_comp]
  simp

private theorem shiftedRisingPochhammer_succ {K : Type*} [Field K] (a : K) (n : ℕ) :
    shiftedRisingPochhammer a (n + 1) =
      shiftedRisingPochhammer a n * (X + Polynomial.C (a + (n + 1 : ℕ))) := by
  have he : a + 1 + (n : K) = a + (n + 1 : ℕ) := by push_cast; ring
  unfold shiftedRisingPochhammer
  rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ← C_eq_natCast,
    add_assoc, ← map_add, he]

section SmallDivisors

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [hAlg : NormedAlgebra ℚ_[p] K]

include hAlg

private theorem norm_ratShift (a : ℚ) (j : ℕ) :
    ‖(a : K) + (j + 1 : ℕ)‖ = ‖(a : ℚ_[p]) + (j + 1 : ℕ)‖ := by
  rw [← norm_algebraMap' K ((a : ℚ_[p]) + (j + 1 : ℕ)), map_add, map_natCast, map_ratCast]

private theorem one_le_norm_ratShift_mul (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ))
    (n j : ℕ) (hj : j < n) :
    1 ≤ ‖(a : K) + (j + 1 : ℕ)‖ * (((a.num.natAbs : ℝ) + (a.den : ℝ)) * ((n : ℝ) + 1)) := by
  let z : ℤ := -((j + 1 : ℕ) : ℤ)
  let C : ℝ := (a.num.natAbs : ℝ) + (a.den : ℝ)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by exact_mod_cast a.den_pos)
  have hz : z.natAbs = j + 1 := by simp only [z, Int.natAbs_neg, Int.natAbs_natCast]
  have h := padicNorm_rat_sub_intCast_lower p a z (ha z)
  simp only [hz, z, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add] at h
  rw [norm_ratShift p a j]
  have hL : 0 < C * ((n : ℝ) + 1) := by positivity
  have hInv : (C * ((n : ℝ) + 1))⁻¹ ≤ ‖(a : ℚ_[p]) + (j + 1 : ℕ)‖ := by
    refine ((inv_le_inv₀ hL (by positivity)).mpr ?_).trans h
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
    exact mul_le_mul_of_nonneg_left (add_le_add_right hj' 1) hC.le
  simpa only [C, mul_comm ‖(a : ℚ_[p]) + (j + 1 : ℕ)‖] using
    (inv_le_iff_one_le_mul₀ hL).mp hInv

variable [IsUltrametricDist K]

/-- In a bounded log degree, the shifted rising Pochhammer differs from its
constant coefficient by at most a polynomial factor in the index. -/
theorem norm_shiftedRisingPochhammer_coeff_le (a : ℚ) (ha : ∀ z : ℤ, a ≠ (z : ℚ))
    (n k : ℕ) :
    ‖(shiftedRisingPochhammer (a : K) n).coeff k‖ ≤
      ‖(ascPochhammer K n).eval ((a : K) + 1)‖ *
        (((a.num.natAbs : ℝ) + (a.den : ℝ)) * ((n : ℝ) + 1)) ^ k := by
  let B : ℝ := ((a.num.natAbs : ℝ) + (a.den : ℝ)) * ((n : ℝ) + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBound (m : ℕ) (hm : m ≤ n) (k : ℕ) :
      ‖(shiftedRisingPochhammer (a : K) m).coeff k‖ ≤
        ‖(ascPochhammer K m).eval ((a : K) + 1)‖ * B ^ k := by
    induction m generalizing k with
    | zero => cases k <;> simp [shiftedRisingPochhammer, coeff_one, Nat.succ_ne_zero, pow_nonneg hB]
    | succ m ih =>
      cases k with
      | zero => simp
      | succ k =>
        let c : K := (a : K) + (m + 1 : ℕ)
        have hSmall : 1 ≤ ‖c‖ * B := one_le_norm_ratShift_mul p a ha n m hm
        have hEv : (ascPochhammer K (m + 1)).eval ((a : K) + 1) =
            (ascPochhammer K m).eval ((a : K) + 1) * c := by
          rw [ascPochhammer_succ_eval]
          congr 1
          dsimp [c]
          push_cast
          ring
        rw [shiftedRisingPochhammer_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C, hEv,
          norm_mul]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · calc
            _ ≤ ‖(ascPochhammer K m).eval ((a : K) + 1)‖ * B ^ k := ih (Nat.le_of_succ_le hm) k
            _ ≤ (‖(ascPochhammer K m).eval ((a : K) + 1)‖ * B ^ k) * (‖c‖ * B) :=
              le_mul_of_one_le_right (by positivity) hSmall
            _ = _ := by rw [pow_succ]; ring
        · rw [norm_mul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm) (k + 1)) (norm_nonneg _)
  exact hBound n le_rfl k

end SmallDivisors

section Radius

variable {K : Type*} [NontriviallyNormedField K]

private theorem le_radius_of_polynomial_coefficient_growth (f g : ℕ → K)
    (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (h : ∀ n, ‖g n‖ ≤ ‖f n‖ * (D * ((n : ℝ) + 1) ^ k)) :
    (FormalMultilinearSeries.ofScalars K f).radius ≤
      (FormalMultilinearSeries.ofScalars K g).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  by_cases hr0 : r = 0
  · simp [hr0]
  obtain ⟨s, hrs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hrs' : (r : ℝ) < (s : ℝ) := by exact_mod_cast hrs
  have hrPos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hsPos : 0 < (s : ℝ) := hrPos.trans hrs'
  let q : ℝ := (r : ℝ) / (s : ℝ)
  have hq : 0 < q := div_pos hrPos hsPos
  have hq' : q < 1 := (div_lt_one hsPos).mpr hrs'
  have hT : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ k * q ^ n) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one k hq.le hq').comp
      (tendsto_add_atTop_nat 1)).const_mul q⁻¹
    rw [mul_zero] at ht
    apply ht.congr
    intro n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ q n]
    rw [show q⁻¹ * (((n : ℝ) + 1) ^ k * (q ^ n * q)) =
        (q⁻¹ * q) * (((n : ℝ) + 1) ^ k * q ^ n) by ring, inv_mul_cancel₀ hq.ne', one_mul]
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ hT).exists_norm_le
  obtain ⟨B, hB, hBs⟩ := (FormalMultilinearSeries.ofScalars K f).norm_mul_pow_le_of_lt_radius hs
  apply (FormalMultilinearSeries.ofScalars K g).le_radius_of_bound (D * B * A)
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hAn : ((n : ℝ) + 1) ^ k * q ^ n ≤ A :=
    (le_abs_self _).trans (hA _ (Set.mem_range_self n))
  have hBn := hBs n
  rw [FormalMultilinearSeries.ofScalars_norm] at hBn
  calc
    _ ≤ (‖f n‖ * (D * ((n : ℝ) + 1) ^ k)) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = D * (‖f n‖ * (s : ℝ) ^ n) * (((n : ℝ) + 1) ^ k * q ^ n) := by
      dsimp only [q]
      rw [div_pow]
      field_simp [hsPos.ne']
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hBn hD) hAn (by positivity) (by positivity)

end Radius

section FourierRadius

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [hAlg : NormedAlgebra ℚ_[p] K]

include hAlg

private theorem norm_risingPochhammer_le_factorial (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) (n : ℕ) :
    ‖(ascPochhammer K n).eval ((a : K) + 1)‖ ≤ ‖(n.factorial : K)‖ := by
  let g : ℚ := (ascPochhammer ℚ n).eval (a + 1)
  have hEvalP : algebraMap ℚ_[p] K ((ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1)) =
      (ascPochhammer K n).eval ((a : K) + 1) := by
    rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map, map_add, map_one, map_ratCast]
  have hg : (g : ℚ_[p]) = (ascPochhammer ℚ_[p] n).eval ((a : ℚ_[p]) + 1) := by
    let f : ℚ →+* ℚ_[p] := Rat.castHom _
    change f g = _
    dsimp only [g]
    rw [← eval₂_at_apply, ← eval_map, ascPochhammer_map, map_add, map_one]
    rfl
  rw [← hEvalP, norm_algebraMap', ← hg, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  by_cases hgn : (g : ℚ_[p]) = 0
  · simp [hgn]
  have hnf : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Padic.norm_eq_zpow_neg_valuation hgn, Padic.valuation_ratCast,
    Padic.norm_eq_zpow_neg_valuation hnf, Padic.valuation_natCast]
  exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (neg_le_neg (shiftedPochhammer_valuation_bounds p a ha hDen n).1)

private theorem radius_mul_factorial_padic (f : ℕ → K) :
    (FormalMultilinearSeries.ofScalars K (fun n => f n * (n.factorial : K))).radius =
      (FormalMultilinearSeries.ofScalars K f).radius / (padicFactorialRadius p : ℝ≥0∞) := by
  let g (n : ℕ) := f n * (n.factorial : K)
  have hg : (fun n => g n / (n.factorial : K)) = f := by
    funext n
    have hne : (n.factorial : K) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ_[p] K), _root_.map_ne_zero]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact mul_div_cancel_right₀ _ hne
  have hr := radius_factorial_normalization_padic p K g
  rw [hg] at hr
  change (FormalMultilinearSeries.ofScalars K g).radius = _
  rw [hr, mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne')
      ENNReal.coe_ne_top]

variable [IsUltrametricDist K]

/-- Every fixed Taylor coefficient of the ascending Pochhammer of the rational shift
enlarges the ordinary radius by at least the reciprocal factorial factor. A fixed scalar
multiplier is allowed, as in an entry of a power of the nilpotent exponent. -/
theorem radius_mul_shiftedRisingPochhammer_coeff_padic (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den) (f : ℕ → K) (k : ℕ) (u : K) :
    (FormalMultilinearSeries.ofScalars K f).radius / (padicFactorialRadius p : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars K
        (fun n => f n * ((shiftedRisingPochhammer (a : K) n).coeff k * u))).radius := by
  rw [← radius_mul_factorial_padic p f]
  let C : ℝ := (a.num.natAbs : ℝ) + (a.den : ℝ)
  apply le_radius_of_polynomial_coefficient_growth _ _ (C ^ k * ‖u‖) (by positivity) k
  intro n
  simp only [norm_mul]
  have h := (norm_shiftedRisingPochhammer_coeff_le (K := K) p a ha n k).trans
    (mul_le_mul_of_nonneg_right (norm_risingPochhammer_le_factorial p a ha hDen n) (by positivity))
  calc
    _ ≤ ‖f n‖ * ((‖(n.factorial : K)‖ * (C * ((n : ℝ) + 1)) ^ k) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg u)) (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring

end FourierRadius

section ExponentMatrix

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] [DecidableEq ι]

/-- Evaluation at a nilpotent matrix only uses the Taylor coefficients below
its given nilpotence bound. -/
theorem aeval_matrix_eq_sum_of_pow_eq_zero (N : Matrix ι ι K) (P : K[X])
    (h : ℕ) (hN : N ^ h = 0) :
    aeval N P = ∑ k ∈ Finset.range h, P.coeff k • N ^ k := by
  let d := max h (P.natDegree + 1)
  have hd : P.natDegree < d := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  rw [aeval_eq_sum_range' hd]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
  intro k _ hkh
  have hle : h ≤ k := Nat.le_of_not_gt fun hlt => hkh (Finset.mem_range.mpr hlt)
  rw [pow_eq_zero_of_le hle hN, smul_zero]

/-- Positive-index formal Fourier prefactor for the exponent matrix `a • 1 + N`. -/
def matrixFourierPochhammer (a : K) (N : Matrix ι ι K) (Y : Matrix ι ι K⟦X⟧) :
    Matrix ι ι K⟦X⟧ := fun i j => PowerSeries.mk fun n =>
  (Y.map (PowerSeries.coeff K n) * aeval N (shiftedRisingPochhammer a n)) i j

/-- The transformed coefficient matrix is the original coefficient matrix multiplied
on the right by the ascending Pochhammer of `N + (a + 1) • 1`. -/
theorem matrixFourierPochhammer_coeff (a : K) (N : Matrix ι ι K) (Y : Matrix ι ι K⟦X⟧)
    (i j : ι) (n : ℕ) :
    PowerSeries.coeff K n (matrixFourierPochhammer a N Y i j) =
      (Y.map (PowerSeries.coeff K n) * aeval (N + (a + 1) • 1) (ascPochhammer K n)) i j := by
  simp only [matrixFourierPochhammer, PowerSeries.coeff_mk, shiftedRisingPochhammer, aeval_comp,
    map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_smul]

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]

/-- The ordinary Fourier radius bound for the full coefficients of one rational exponent
block, including the nilpotent contributions. It holds in any valued extension of `ℚ_[p]`
with its compatible norm. -/
theorem matrixFourierPochhammer_radius_padic (a : ℚ)
    (ha : ∀ z : ℤ, a ≠ (z : ℚ)) (hDen : ¬ p ∣ a.den)
    (N : Matrix ι ι K) (h : ℕ) (hN : N ^ h = 0) (Y : Matrix ι ι K⟦X⟧) :
    matrixPowerSeriesRadius Y / (padicFactorialRadius p : ℝ≥0∞) ≤
      matrixPowerSeriesRadius (matrixFourierPochhammer (a : K) N Y) := by
  let E (i j l : ι) (k : ℕ) : K⟦X⟧ := PowerSeries.mk (fun n =>
    PowerSeries.coeff K n (Y i l) *
      ((shiftedRisingPochhammer (a : K) n).coeff k * (N ^ k) l j))
  refine le_iInf fun i => le_iInf fun j => ?_
  have hEntry : matrixFourierPochhammer (a : K) N Y i j =
      ∑ l : ι, ∑ k ∈ Finset.range h, E i j l k := by
    apply PowerSeries.ext
    intro n
    simp only [matrixFourierPochhammer, PowerSeries.coeff_mk, Matrix.mul_apply, Matrix.map_apply,
      aeval_matrix_eq_sum_of_pow_eq_zero N _ h hN, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, map_sum, E, PowerSeries.coeff_mk]
  rw [hEntry]
  apply le_powerSeriesRadius_sum
  intro l _
  apply le_powerSeriesRadius_sum
  intro k _
  have hRadius := radius_mul_shiftedRisingPochhammer_coeff_padic p a ha hDen
    (fun n => PowerSeries.coeff K n (Y i l)) k ((N ^ k) l j)
  have hRadius' : powerSeriesRadius (Y i l) / (padicFactorialRadius p : ℝ≥0∞) ≤
      powerSeriesRadius (E i j l k) := by
    change (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (Y i l))).radius /
      (padicFactorialRadius p : ℝ≥0∞) ≤
        (FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (E i j l k))).radius
    simpa only [E, PowerSeries.coeff_mk] using hRadius
  exact (ENNReal.div_le_div_right (matrixPowerSeriesRadius_le_entry Y i l) _).trans hRadius'

end ExponentMatrix

end EValuesFactorization
