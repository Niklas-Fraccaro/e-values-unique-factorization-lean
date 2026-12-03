import WideE.AdjointWeightNilpotence
import Mathlib.Algebra.Lie.Sl2
import Mathlib.RingTheory.Nilpotent.Exp

/-! A weight-one coefficient vanishes to first order across its rank-one boundary. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieModule

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [Module ℚ V] [IsScalarTower ℚ k V] [FiniteDimensional k V]

local notation "End" => Module.End k V
local notation "exp" => IsNilpotent.exp

omit [FiniteDimensional k V] in
private theorem exp_apply_of_sqZero {A : End} (hA : IsNilpotent A) (v : V)
    (hv : A (A v) = 0) : exp A v = v + A v := by
  obtain ⟨n, hn⟩ := hA
  have hN : A ^ (n + 2) = 0 := pow_eq_zero_of_le (by omega) hn
  have hHigher (i : ℕ) : (A ^ (1 + (i + 1))) v = 0 := by
    rw [show 1 + (i + 1) = i + 2 by omega, pow_add, Module.End.mul_apply, pow_two,
      Module.End.mul_apply, hv, map_zero]
  rw [IsNilpotent.exp_eq_sum hN, LinearMap.sum_apply, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [LinearMap.smul_apply, hHigher, smul_zero, Finset.sum_const_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    zero_add, pow_zero, pow_one, Module.End.one_apply, add_comm]

/-- In the weight-one root string, the selected coefficient on the
translated positive root family is linear in the root parameter. -/
theorem rankOneBoundaryLinear_in_rootParameter {H E F : End} (hT : IsSl2Triple H E F)
    (v : V) (hv : v ≠ 0) (hHv : H v = v) (hEv : E v = 0)
    (ℓ : V →ₗ[k] k) (hℓ : ℓ (F v) = 0) (t : k) :
    ℓ (exp (t • E) ((exp E * exp (-F) * exp E) v)) = -t * ℓ v := by
  have hE : IsNilpotent E := WideE.isNilpotent_of_lie_eq_smul_ne_zero H E (2 : k) two_ne_zero (hT.lie_h_e_smul k)
  have hF : IsNilpotent F := WideE.isNilpotent_of_lie_eq_smul_ne_zero H F (-2 : k)
    (neg_ne_zero.mpr two_ne_zero) (by rw [hT.lie_lie_smul_f k, neg_smul])
  have hPrimitive : hT.HasPrimitiveVectorWith v (1 : k) := ⟨hv, by simpa using hHv, hEv⟩
  have hFv : (F ^ 2) v = 0 := hPrimitive.pow_toEnd_f_eq_zero_of_eq_nat (n := 1) (by simp)
  have hFF : F (F v) = 0 := by rwa [pow_two, Module.End.mul_apply] at hFv
  have hEF : E (F v) = v := by
    have h := DFunLike.congr_fun hT.lie_e_f v
    change E (F v) - F (E v) = H v at h
    rwa [hEv, map_zero, sub_zero, hHv] at h
  have hExpE : exp E v = v := by
    rw [exp_apply_of_sqZero hE v (by rw [hEv, map_zero]), hEv, add_zero]
  have hExpF : exp (-F) v = v - F v := by
    rw [exp_apply_of_sqZero hF.neg v (by simp [hFF]), LinearMap.neg_apply, sub_eq_add_neg]
  have hEF' : E (v - F v) = -v := by rw [map_sub, hEv, hEF, zero_sub]
  have hW : (exp E * exp (-F) * exp E) v = -F v := by
    rw [Module.End.mul_apply, Module.End.mul_apply, hExpE, hExpF,
      exp_apply_of_sqZero hE (v - F v) (by rw [hEF', map_neg, hEv, neg_zero]), hEF']
    abel
  have hE' : (t • E) (-F v) = -(t • v) := by
    rw [LinearMap.smul_apply, map_neg, hEF, smul_neg]
  have hEE' : (t • E) ((t • E) (-F v)) = 0 := by
    rw [hE', map_neg, map_smul, LinearMap.smul_apply, hEv, smul_zero, smul_zero, neg_zero]
  rw [hW, exp_apply_of_sqZero (hE.smul t) (-F v) hEE', hE', map_add, map_neg, hℓ,
    neg_zero, zero_add, map_neg, map_smul, smul_eq_mul, neg_mul]

end

end EValuesFactorization
