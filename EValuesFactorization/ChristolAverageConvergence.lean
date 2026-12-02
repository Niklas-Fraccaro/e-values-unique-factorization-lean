import EValuesFactorization.ChristolRootAverages
import EValuesFactorization.GaussNorm
import EValuesFactorization.PadicFactorialRate

/-! Analytic convergence of the average in Christol's weak Frobenius step. -/

noncomputable section

open Finset
open scoped NNReal ENNReal

namespace EValuesFactorization

/-- The factorial radius factor is strictly smaller than one at every p-adic place. -/
theorem padicFactorialRadius_lt_one (p : ℕ) [Fact p.Prime] :
    padicFactorialRadius p < 1 := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold padicFactorialRadius
  exact NNReal.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
    (neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp₁)))

section NormedSeries

variable {E : Type*} [NontriviallyNormedField E]

/-- A factorial-divided series whose radius exceeds the factorial radius has
absolutely summable undivided coefficients. -/
theorem summable_norm_of_div_factorial_radius_gt_factorialRadius (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] E] (A : ℕ → E)
    (hRadius : (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => A n / (n.factorial : E))).radius) :
    Summable fun n => ‖A n‖ := by
  rw [radius_factorial_normalization_padic p E A] at hRadius
  have hR : 1 < (FormalMultilinearSeries.ofScalars E A).radius := by
    by_contra! h
    exact not_le_of_gt hRadius ((mul_le_mul' le_rfl h).trans_eq (mul_one _))
  have hS := (FormalMultilinearSeries.ofScalars E A).summable_norm_mul_pow
    (r := 1) (by simpa only [ENNReal.coe_one] using hR)
  simpa only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using hS

/-- Solubility of the factorial-divided series at unit radius forces absolute
summability of the undivided coefficients. -/
theorem summable_norm_of_div_factorial_radius_one (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] E] (A : ℕ → E)
    (hSoluble : 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => A n / (n.factorial : E))).radius) :
    Summable fun n => ‖A n‖ := by
  have hπ : (padicFactorialRadius p : ℝ≥0∞) < 1 := by
    exact_mod_cast padicFactorialRadius_lt_one p
  exact summable_norm_of_div_factorial_radius_gt_factorialRadius p A (hπ.trans_le hSoluble)

end NormedSeries

section Tate

variable {K E : Type*} [NormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E]
  [Fact (0 < (1 : ℝ≥0))]

set_option maxHeartbeats 800000 in
private theorem summable_tateDisk_of_bounded_weights {ρ : ℝ≥0} [Fact (0 < ρ)] (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] E] (f : TateDisk K ρ →+* E)
    (hf : Isometry f) (A : ℕ → TateDisk K ρ)
    (hRadius : (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n) / (n.factorial : E))).radius)
    (u : ℕ → K) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Summable fun n => u n • A n := by
  have hS : Summable (fun n : ℕ => ‖f (A n)‖) :=
    summable_norm_of_div_factorial_radius_gt_factorialRadius p (fun n : ℕ => f (A n)) hRadius
  have hNorm (n : ℕ) : ‖f (A n)‖ = ‖A n‖ := by
    simpa only [map_zero, dist_zero_right] using hf.dist_eq (A n) 0
  have hA : Summable (fun n : ℕ => ‖A n‖) := by simpa only [hNorm] using hS
  let t (n : ℕ) : TateDisk K ρ := u n • A n
  have hBound (n : ℕ) : ‖t n‖ ≤ ‖A n‖ :=
    (norm_smul_le (u n) (A n)).trans (mul_le_of_le_one_left (norm_nonneg _) (hu n))
  have ht : Summable (fun n : ℕ => ‖t n‖) :=
    hA.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  exact ht.of_norm

set_option maxHeartbeats 800000 in
/-- Every power of the primitive pth root gives a convergent sum on the Tate
disk when the factorial-divided series exceeds the factorial radius. -/
theorem summable_christol_shifted_terms_of_radius_gt_factorialRadius {ρ : ℝ≥0} [Fact (0 < ρ)]
    (p : ℕ) [Fact p.Prime]
    [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    (f : TateDisk K ρ →+* E) (hf : Isometry f)
    (A : ℕ → TateDisk K ρ)
    (hRadius : (padicFactorialRadius p : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n) / (n.factorial : E))).radius)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (i : ℕ) (hi : i < p) :
    Summable fun n => ((ζ ^ i - 1) ^ n / (n.factorial : K)) • A n := by
  apply summable_tateDisk_of_bounded_weights p f hf A hRadius
  by_cases h : i = 0
  · intro n
    subst i
    simp only [pow_zero, sub_self]
    cases n <;> simp
  · have hp : p.Prime := Fact.out
    have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd))).symm
    exact norm_primitiveRoot_sub_one_pow_div_factorial_le_one (hζ.pow_of_coprime i hcop)

/-- Every power of the chosen primitive pth root gives a convergent summation
in the Tate disk whenever the factorial-divided coefficients are soluble. -/
theorem summable_christol_shifted_terms (p : ℕ) [Fact p.Prime]
    [CharZero K] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E]
    (f : TateDisk K 1 →+* E) (hf : Isometry f) (A : ℕ → TateDisk K 1)
    (hSoluble : 1 ≤ (FormalMultilinearSeries.ofScalars E
      (fun n => f (A n) / (n.factorial : E))).radius)
    (ζ : K) (hζ : IsPrimitiveRoot ζ p) (i : ℕ) (hi : i < p) :
    Summable fun n => ((ζ ^ i - 1) ^ n / (n.factorial : K)) • A n := by
  have hπ : (padicFactorialRadius p : ℝ≥0∞) < 1 := by
    exact_mod_cast padicFactorialRadius_lt_one p
  exact summable_christol_shifted_terms_of_radius_gt_factorialRadius p f hf A
    (hπ.trans_le hSoluble) ζ hζ i hi

/-- The entrywise analytic average used in the weak Frobenius calculation.
The preceding convergence theorem guarantees each infinite sum on the soluble disk. -/
def christolFrobeniusAverage (p : ℕ) (ζ : K) (A : ℕ → TateDisk K 1) : TateDisk K 1 :=
  (p : K)⁻¹ • ∑ i ∈ range p, ∑' n, ((ζ ^ i - 1) ^ n / (n.factorial : K)) • A n

end Tate

end EValuesFactorization
