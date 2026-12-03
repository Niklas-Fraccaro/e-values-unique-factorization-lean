import EValuesFactorization.AnalyticEulerFrobeniusPrefix
import EValuesFactorization.FormalEulerReductionRescale
import EValuesFactorization.LogTateGaussNorm
import EValuesFactorization.PadicControlledScaling
import EValuesFactorization.TateDiskEulerUnit
import Mathlib.Data.Nat.Log

/-! Iterating quantitative Frobenius descent for a nilpotent regular-singular residue. -/

noncomputable section

open StrictEUnit EValuesFactorization.TateDisk
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

private theorem one_le_matrixPowerSeriesRadius_of_bounded_coefficients
    {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] (G : Matrix ι ι K⟦X⟧)
    {C : ℝ} (hG : ∀ n i j, ‖PowerSeries.coeff K n (G i j)‖ ≤ C) :
    1 ≤ matrixPowerSeriesRadius G := by
  refine le_iInf fun i => le_iInf fun j => ?_
  let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (G i j))
  change (↑(1 : ℝ≥0) : ℝ≥0∞) ≤ F.radius
  apply F.le_radius_of_bound C
  intro n
  simpa only [F, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one] using hG n i j

set_option maxHeartbeats 2700000 in
/-- A nilpotent normalized Euler reduction satisfies a finite coefficient
bound given by the ordinary radius and a polynomial allowance. The exponent
counts the Frobenius descents of the prescribed prefix. -/
theorem nilpotentEulerReduction_coeff_prefix_bound (p d n : ℕ) [Fact p.Prime] :
    ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
      [FiniteDimensional ℚ_[p] K], ∀
      (G Y : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧)
      (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K), IsNilpotent M →
      (PowerSeries.constantCoeff K).mapMatrix Y = 1 →
      Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M →
      ∀ R : ℝ≥0, 0 < R → R ≤ 1 → (R : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y → ∀ C : ℝ, 1 ≤ C →
      (∀ m i j, ‖PowerSeries.coeff K m (G i j)‖ ≤ C) →
      ∀ m ≤ n, ∀ i j, (R : ℝ) ^ m * ‖PowerSeries.coeff K m (Y i j)‖ ≤
        C ^ d * (p : ℝ) ^ ((d + 1) * (1 + Nat.log p n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K _ _ _ _ G Y M hM hY₀ hY R hR₀ hR₁ hYrad C hC hG
    let J := Fin (d + 1)
    have hp := (Fact.out : p.Prime)
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpR₀ : (0 : ℝ) < p := zero_lt_one.trans hpR
    obtain ⟨k, a, haNorm₀, haR, hControl⟩ :=
      exists_powerRoot_norm_lt_with_prefix_control (K := K) p n
        (by exact_mod_cast hR₀) (by exact_mod_cast hR₁)
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let L := PowerRootExtension K ((p : K) ^ k) (n + 1)
    letI : NontriviallyNormedField L := finitePadicExtensionNormedField p (K := K) (L := L)
    letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra p
    letI : IsUltrametricDist L := finitePadicExtension_isUltrametricDist p (K := K)
    letI : CompleteSpace L := finitePadicExtension_complete p (K := K)
    letI : NormedAlgebra ℚ_[p] L := finitePadicExtensionBaseNormedAlgebra p (K := K)
    letI : FiniteDimensional ℚ_[p] L := finitePadicExtension_finiteDimensional p (K := K)
    letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    letI : Fact (0 < (1 : ℝ≥0)) := ⟨zero_lt_one⟩
    have ha₀ : a ≠ 0 := norm_pos_iff.mp haNorm₀
    have ha₁ : ‖a‖ < 1 := haR.trans_le (by exact_mod_cast hR₁)
    let f := algebraMap K L
    let σ := (PowerSeries.rescale a).comp (PowerSeries.map f)
    let Y' := σ.mapMatrix Y
    let G' := σ.mapMatrix G
    let M' := f.mapMatrix M
    obtain ⟨hY'₀, hY', hNorm, hRadius⟩ := map_rescale_formalEulerReduction a G Y M hY₀ hY
    have hM' : IsNilpotent M' := by
      obtain ⟨e, he⟩ := hM
      refine ⟨e, ?_⟩
      change (f.mapMatrix M) ^ e = 0
      rw [← map_pow, he, map_zero]
    have hAnorm : (‖a‖₊ : ℝ≥0∞) < (R : ℝ≥0∞) := by
      exact_mod_cast haR
    have hr (H : Matrix J J K⟦X⟧) (hH : (R : ℝ≥0∞) ≤ matrixPowerSeriesRadius H) :
        1 < matrixPowerSeriesRadius (σ.mapMatrix H) := by
      rw [hRadius H ha₀, ENNReal.lt_div_iff_mul_lt (Or.inl (by simp [ha₀])) (Or.inl ENNReal.coe_ne_top), one_mul]
      exact hAnorm.trans_le hH
    have hGr := hr G ((by exact_mod_cast hR₁ : (R : ℝ≥0∞) ≤ 1).trans
      (one_le_matrixPowerSeriesRadius_of_bounded_coefficients G hG))
    choose entries hEntries using fun i j => exists_taylor_eq_of_lt_powerSeriesRadius (G' i j)
      (hGr.trans_le (matrixPowerSeriesRadius_le_entry G' i j))
    let A : Matrix J J (TateDisk L 1) := entries
    have hA : (taylor 1).mapMatrix A = G' := Matrix.ext hEntries
    have hANorm (i j : J) : ‖A i j‖ ≤ C := by
      by_cases h : A i j = 0
      · rw [h, norm_zero]
        exact zero_le_one.trans hC
      obtain ⟨m, hm⟩ := exists_weighted_taylor_coeff_eq_norm (A i j) h
      rw [NNReal.coe_one, one_pow, mul_one, hEntries i j, hNorm] at hm
      rw [← hm]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha₁.le)
        |>.trans (hG m i j)
    have hDet : PowerSeries.constantCoeff L Y'.det ≠ 0 := by
      rw [RingHom.map_det, hY'₀, Matrix.det_one]
      exact one_ne_zero
    obtain ⟨B, hB, hBEq⟩ := exists_unit_analyticEulerReduction_of_lt_radius A Y' M'
      hDet (hr Y hYrad) (by rwa [hA])
    have hB₀ : (evalAtZero 1).mapMatrix (B : Matrix J J (TateDisk L 1)) = 1 := by
      change (PowerSeries.constantCoeff L).mapMatrix Y' = 1 at hY'₀
      rw [← hY'₀, ← hB]
      exact Matrix.ext fun i j => (constantCoeff_taylor 1 ((B : Matrix J J (TateDisk L 1)) i j)).symm
    obtain ⟨T, W, N, hW₀, hWeq, hWNil, hWrad, hTNorm, hPrefix⟩ :=
      exists_nilpotentEulerFrobenius_prefix_descent_of_taylor p A B M' hM' hB₀ hBEq hC hANorm
    have hLift {D : ℝ} (hD : 0 ≤ D)
        (hW : ∀ k ≤ n / p, ∀ i j, ‖PowerSeries.coeff L k (W i j)‖ ≤ D) :
        ∀ m ≤ n, ∀ i j, (R : ℝ) ^ m * ‖PowerSeries.coeff K m (Y i j)‖ ≤ C ^ d * D * p := by
      intro m hm i j
      have hBound := hPrefix n D hD hW m hm i j
      change ‖PowerSeries.coeff L m (((taylor 1).mapMatrix
        (B : Matrix J J (TateDisk L 1))) i j)‖ ≤ _ at hBound
      rw [hB, hNorm] at hBound
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpR₀).mp (hControl m hm))
        (norm_nonneg (PowerSeries.coeff K m (Y i j)))
      refine h.trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hBound hpR₀.le
    by_cases hSmall : n / p = 0
    · have hInit (k : ℕ) (hk : k ≤ n / p) (i j : J) : ‖PowerSeries.coeff L k (W i j)‖ ≤ 1 := by
        rw [hSmall, Nat.le_zero] at hk
        subst k
        have hW := congrArg (fun Q : Matrix J J L => Q i j) hW₀
        change PowerSeries.constantCoeff L (W i j) = (1 : Matrix J J L) i j at hW
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hW, Matrix.one_apply]
        split_ifs <;> simp
      intro m hm i j
      have h := hLift zero_le_one hInit m hm i j
      rw [mul_one] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hC) _))
      nth_rw 1 [← pow_one (p : ℝ)]
      exact pow_le_pow_right₀ hpR.le (Nat.mul_pos (Nat.succ_pos d) (by omega))
    · have hnP := (Nat.div_pos_iff.mp (Nat.pos_of_ne_zero hSmall)).2
      have hn : 0 < n := hp.pos.trans_le hnP
      have hLt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hDesc := ih (n / p) hLt L T W N hWNil hW₀ hWeq 1 zero_lt_one le_rfl
        (by simpa only [ENNReal.coe_one] using hWrad) (p : ℝ) hpR.le hTNorm
      intro m hm i j
      let E := (p : ℝ) ^ d * (p : ℝ) ^ ((d + 1) * (1 + Nat.log p (n / p)))
      have hE : 0 ≤ E := by dsimp [E]; positivity
      refine (hLift hE (by simpa only [NNReal.coe_one, one_pow, one_mul] using hDesc) m hm i j).trans_eq ?_
      have hLog : 1 + Nat.log p (n / p) = Nat.log p n := by
        rw [Nat.log_div_base]
        have hPos : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hnP)
        omega
      have hExp : d + ((d + 1) * (1 + Nat.log p (n / p))) + 1 = (d + 1) * (1 + Nat.log p n) := by
        rw [hLog, mul_add, mul_one]
        omega
      calc
        _ = C ^ d * (((p : ℝ) ^ d * (p : ℝ) ^ ((d + 1) * (1 + Nat.log p (n / p)))) *
            (p : ℝ) ^ 1) := by rw [pow_one]; dsimp [E]; ring
        _ = _ := by rw [← pow_add, ← pow_add, hExp]

end EValuesFactorization
