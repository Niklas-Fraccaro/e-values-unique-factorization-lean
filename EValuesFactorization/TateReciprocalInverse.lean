import EValuesFactorization.TateDiskSubstitution
import Mathlib.Algebra.GeomSum

/-! Analytic inverse branches of tame reciprocal power maps on smaller disks. -/

noncomputable section

open Finset IsUltrametricDist
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

omit [CompleteSpace K] [Fact (0 < r)] in
private theorem eq_one_of_tame_root_close {m : ℕ} (hm : ‖(m : K)‖ = 1)
    {x : K} (hPow : x ^ m = 1) (hr : r < 1) (hx : ‖x - 1‖ ≤ r) : x = 1 := by
  classical
  have hxNorm : ‖x‖ ≤ 1 := by
    rw [← sub_add_cancel x 1]
    exact (norm_add_one_le_max_norm_one _).trans (max_le (hx.trans (by exact_mod_cast hr.le)) le_rfl)
  have hDist (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, show x ^ n * x - 1 = (x ^ n - 1) * x + (x - 1) by ring]
      apply (norm_add_le_max _ _).trans
      rw [_root_.norm_mul]
      exact max_le ((mul_le_of_le_one_right (norm_nonneg _) hxNorm).trans ih) hx
  by_contra hNe
  have hSum : (∑ i ∈ range m, x ^ i) = 0 := by
    have h := geom_sum_mul x m
    rw [hPow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hNe)
  have h : ‖∑ i ∈ range m, (x ^ i - 1)‖ ≤ (r : ℝ) :=
    norm_sum_le_of_forall_le_of_nonneg (NNReal.coe_nonneg r) (fun i _ => hDist i)
  rw [sum_sub_distrib, hSum, sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub, norm_neg, hm] at h
  exact (not_le_of_gt (by exact_mod_cast hr : (r : ℝ) < 1)) h

omit [CompleteSpace K] [IsUltrametricDist K] [Fact (0 < r)] in
private theorem norm_natCast_eq_one_of_tame (p m : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hm : ¬ p ∣ m) : ‖(m : K)‖ = 1 := by
  have hm₀ : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have h := Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm₀ : (m : ℚ_[p]) ≠ 0)
  rw [Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hm] at h
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  simpa only [Nat.cast_zero, neg_zero, zpow_zero] using h

set_option maxHeartbeats 1300000 in
/-- The reciprocal power map admits a centered analytic inverse on every
smaller unit disk when the power degree is prime to the residue
characteristic. The inverse takes the same disk into itself. -/
theorem exists_tate_reciprocalPowerInverse (p m : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hm : ¬ p ∣ m) (hr : r < 1) (t : K) (ht : ‖t‖ = 1) :
    ∃ a : TateDisk K r, ‖a‖ ≤ r ∧ evalAtZero r a = 0 ∧
      (algebraMap K (TateDisk K r) t + a) ^ m *
        (algebraMap K (TateDisk K r) ((t ^ m)⁻¹) + coordinate r) = 1 := by
  let e := algebraMap K (TateDisk K r)
  let x := coordinate (K := K) r
  let c := (t ^ m)⁻¹
  let h := e c⁻¹ * x
  have ht₀ : t ≠ 0 := by
    intro h
    rw [h, norm_zero] at ht
    exact zero_ne_one ht
  have hc₀ : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ht₀)
  have hc : ‖c‖ = 1 := by simp [c, norm_inv, norm_pow, ht]
  have hh : ‖h‖ = r := by
    change ‖e c⁻¹ * x‖ = _
    rw [TateDisk.norm_mul, norm_algebraMap', norm_inv, hc, inv_one, norm_coordinate, one_mul]
  obtain ⟨w, hUnit, hW, hDist⟩ := exists_tame_principalUnit_root_on_disk hm
    (show ‖h‖ < 1 by rw [hh]; exact_mod_cast hr)
  obtain ⟨wU, hwU⟩ := hUnit
  let wInv : TateDisk K r := ↑wU⁻¹
  have hProd : wInv * w = 1 := hwU ▸ wU.inv_mul
  have hNormW : ‖w‖ = 1 := by
    have hlt : ‖w - 1‖ < 1 := hDist.trans_lt (by rw [hh]; exact_mod_cast hr)
    have h := norm_add_eq_max_of_norm_ne_norm (x := w - 1) (y := 1)
      (by simpa only [norm_one] using hlt.ne)
    simpa only [sub_add_cancel, norm_one, max_eq_right hlt.le] using h
  have hNormInv : ‖wInv‖ = 1 := by
    have h := congrArg norm hProd
    rwa [TateDisk.norm_mul, hNormW, mul_one, norm_one] at h
  have hCenter : evalAtZero r w = 1 := by
    have hPow₀ : (evalAtZero r w) ^ m = 1 := by
      have h' := congrArg (evalAtZero r) hW
      change evalAtZero r (w ^ m) = evalAtZero r (1 + e c⁻¹ * x) at h'
      rwa [map_pow, map_add, map_one, map_mul, evalAtZero_coordinate, mul_zero, add_zero] at h'
    have hCenterDist : ‖evalAtZero r w - 1‖ ≤ r := by
      have h' := (weighted_taylor_coeff_le r (w - 1) 0).trans hDist
      rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylor, map_sub,
        map_one, hh] at h'
      exact h'
    exact eq_one_of_tame_root_close (norm_natCast_eq_one_of_tame p m hm) hPow₀ hr hCenterDist
  have hInvCenter : evalAtZero r wInv = 1 := by
    have h' := congrArg (evalAtZero r) hProd
    rwa [map_mul, hCenter, mul_one, map_one] at h'
  let a := e t * (wInv - 1)
  have haBound : ‖a‖ ≤ r := by
    have hEq : wInv - 1 = -(wInv * (w - 1)) := by rw [mul_sub, hProd, mul_one, neg_sub]
    change ‖e t * (wInv - 1)‖ ≤ _
    rw [TateDisk.norm_mul, norm_algebraMap', ht, one_mul, hEq, norm_neg, TateDisk.norm_mul,
      hNormInv, one_mul]
    exact hDist.trans_eq hh
  have haCenter : evalAtZero r a = 0 := by
    change evalAtZero r (e t * (wInv - 1)) = 0
    rw [map_mul, map_sub, hInvCenter, map_one, sub_self, mul_zero]
  have hUp : e t + a = e t * wInv := by dsimp [a]; ring
  have hV : e c + x = e c * w ^ m := by
    rw [hW, mul_add, mul_one]
    change e c + x = e c + e c * (e c⁻¹ * x)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
  have hConst : (e t) ^ m * e c = 1 := by
    rw [← map_pow, ← map_mul, show c = (t ^ m)⁻¹ from rfl, mul_inv_cancel₀ (pow_ne_zero _ ht₀), map_one]
  have hWPower : wInv ^ m * w ^ m = 1 := by rw [← mul_pow, hProd, one_pow]
  refine ⟨a, haBound, haCenter, ?_⟩
  change (e t + a) ^ m * (e c + x) = 1
  rw [hUp, hV, mul_pow]
  calc
    _ = ((e t) ^ m * e c) * (wInv ^ m * w ^ m) := by ring
    _ = _ := by rw [hConst, hWPower, one_mul]

end EValuesFactorization.TateDisk
