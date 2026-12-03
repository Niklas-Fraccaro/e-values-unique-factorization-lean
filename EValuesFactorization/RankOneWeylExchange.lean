import WideE.AdjointExponential
import Mathlib.Algebra.Lie.Sl2
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.NoncommRing

/-! Weyl-word calculations for rank-one exchange in a faithful matrix representation. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

private theorem exp_conjugate_of_ad_cube_zero (X Y : Mat) (hX : IsNilpotent X)
    (hY : ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ = 0) :
    exp X * Y * exp (-X) = Y + ⁅X, Y⁆ + ((2 : ℚ)⁻¹) • ⁅X, ⁅X, Y⁆⁆ := by
  rw [← leftAdjointExp_eq_exponential_conjugation (k := k) X hX]
  let D := (leftAdjointDerivation k X).toLinearMap
  have hD (Z : Mat) : D Z = ⁅X, Z⁆ := leftAdjointDerivation_apply k _ _
  have hD₃ : (D ^ 3) Y = 0 := by
    rw [pow_succ', pow_succ', pow_one, Module.End.mul_apply, Module.End.mul_apply, hD, hD, hD, hY]
  have hHigher (n : ℕ) : (D ^ (3 + n)) Y = 0 := by
    rw [add_comm, pow_add, Module.End.mul_apply, hD₃, map_zero]
  obtain ⟨n, hn⟩ : IsNilpotent D := isNilpotent_leftAdjointDerivation_of_isNilpotent X hX
  have hZero : D ^ (3 + n) = 0 := pow_eq_zero_of_le (by omega) hn
  change exp D Y = _
  rw [IsNilpotent.exp_eq_sum hZero, LinearMap.sum_apply, Finset.sum_range_add]
  simp only [LinearMap.smul_apply, hHigher, smul_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one,
    Module.End.one_apply, zero_add, pow_succ' D 1, Module.End.mul_apply, hD]

/-- The usual Weyl word from an `sl₂` triple negates the Cartan matrix. -/
theorem rankOneWeylWord_mul_cartan (H E F : Mat) (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F) :
    (exp E * exp (-F) * exp E) * H = -H * (exp E * exp (-F) * exp E) := by
  let B := exp E
  let b := exp (-E)
  let C := exp (-F)
  let c := exp F
  have hEh : ⁅E, H⁆ = -((2 : k) • E) := by rw [← lie_skew E H, t.lie_h_e_smul k]
  have hFh : ⁅-F, H⁆ = -((2 : k) • F) := by
    rw [neg_lie, ← lie_skew F H, t.lie_lie_smul_f k, neg_neg]
  have hFe : ⁅-F, E⁆ = H := by rw [neg_lie, ← lie_skew F E, t.lie_e_f, neg_neg]
  have hB_H : B * H * b = H - (2 : k) • E := by
    change exp E * H * exp (-E) = _
    rw [exp_conjugate_of_ad_cube_zero E H hE (by simp [hEh, lie_neg, lie_smul]),
      hEh, lie_neg, lie_smul, lie_self, smul_zero, neg_zero, smul_zero, add_zero, sub_eq_add_neg]
  have hB_E : B * E * b = E := by
    change exp E * E * exp (-E) = _
    rw [exp_conjugate_of_ad_cube_zero E E hE (by simp), lie_self, lie_zero, smul_zero, add_zero, add_zero]
  have hC_H : C * H * c = H - (2 : k) • F := by
    change exp (-F) * H * exp F = _
    rw [show exp F = exp (-(-F)) from congrArg exp (neg_neg F).symm]
    rw [exp_conjugate_of_ad_cube_zero (-F) H hF.neg (by simp [hFh, lie_neg, lie_smul, neg_lie]),
      hFh, lie_neg, lie_smul, neg_lie, lie_self, neg_zero, smul_zero, neg_zero, smul_zero, add_zero,
      sub_eq_add_neg]
  have hHalf : ((2 : ℚ)⁻¹) • (-((2 : k) • F)) = -F := by
    rw [← IsScalarTower.algebraMap_smul k ((2 : ℚ)⁻¹), smul_neg, smul_smul, map_inv₀, map_ofNat,
      inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
  have hC_E : C * E * c = E + H - F := by
    change exp (-F) * E * exp F = _
    rw [show exp F = exp (-(-F)) from congrArg exp (neg_neg F).symm]
    rw [exp_conjugate_of_ad_cube_zero (-F) E hF.neg (by simp [hFe, hFh, lie_neg, lie_smul, neg_lie]),
      hFe, hFh, hHalf, sub_eq_add_neg]
  have hMid : C * (B * H * b) * c = -H - (2 : k) • E := by
    rw [hB_H, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hC_H, hC_E]
    simp only [smul_sub, smul_add, two_smul]
    abel
  have hConj : B * (C * (B * H * b) * c) * b = -H := by
    rw [hMid, mul_sub, sub_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, hB_H, hB_E]
    abel
  have hbB : b * B = 1 := IsNilpotent.exp_neg_mul_exp_self hE
  have hcC : c * C = 1 := IsNilpotent.exp_mul_exp_neg_self hF
  calc
    (B * C * B) * H = (B * C * B) * H * (b * (c * (b * B) * C) * B) := by
      rw [hbB, mul_one, hcC, mul_one, hbB, mul_one]
    _ = (B * (C * (B * H * b) * c) * b) * (B * C * B) := by noncomm_ring
    _ = -H * (B * C * B) := by rw [hConj]

end

end EValuesFactorization
