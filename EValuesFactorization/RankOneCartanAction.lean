import EValuesFactorization.RankOneWeylExchange

/-! The rank-one Weyl word acts on the full Cartan by the corresponding coreflection. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

private theorem commute_exponential_right {X Y : Mat} (h : Commute X Y) (hY : IsNilpotent Y) :
    Commute X (exp Y) := by
  obtain ⟨n, hn⟩ := hY
  change X * exp Y = exp Y * X
  rw [IsNilpotent.exp_eq_sum hn, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, smul_mul_assoc, (h.pow_right i).eq]

set_option maxHeartbeats 850000 in
/-- The Weyl word reflects every direction for which the two root vectors
have opposite eigenvalues. -/
theorem rankOneWeylWord_mul_rootDirection (H E F X : Mat) (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F) (a : k)
    (hXE : ⁅X, E⁆ = a • E) (hXF : ⁅X, F⁆ = (-a) • F) :
    let W := exp E * exp (-F) * exp E
    W * X = (X - a • H) * W := by
  let W := exp E * exp (-F) * exp E
  let c := a / 2
  let Y := X - c • H
  have hc : c * (2 : k) = a := div_mul_cancel₀ _ (two_ne_zero : (2 : k) ≠ 0)
  have hE₀ : Commute Y E := by
    change Y * E = E * Y
    apply sub_eq_zero.mp
    change ⁅Y, E⁆ = 0
    change ⁅X - c • H, E⁆ = 0
    rw [sub_lie, smul_lie, hXE, t.lie_h_e_smul k, smul_smul, hc, sub_self]
  have hF₀ : Commute Y F := by
    change Y * F = F * Y
    apply sub_eq_zero.mp
    change ⁅Y, F⁆ = 0
    change ⁅X - c • H, F⁆ = 0
    rw [sub_lie, smul_lie, hXF, t.lie_lie_smul_f k, smul_neg, smul_smul, hc, neg_smul, sub_self]
  have hYE := commute_exponential_right hE₀ hE
  have hYF := commute_exponential_right hF₀.neg_right hF.neg
  have hYW : Commute Y W := (hYE.mul_right hYF).mul_right hYE
  have hH : W * H = -H * W := rankOneWeylWord_mul_cartan H E F t hE hF
  have hX : Y + c • H = X := by
    change X - c • H + c • H = X
    exact sub_add_cancel _ _
  have hY : Y - c • H = X - a • H := by
    change X - c • H - c • H = X - a • H
    rw [sub_sub, ← add_smul, ← mul_two, hc]
  change W * X = (X - a • H) * W
  calc
    W * X = W * (Y + c • H) := by rw [hX]
    _ = Y * W + c • (-H * W) := by rw [mul_add, mul_smul_comm, hH, ← hYW.eq]
    _ = (Y - c • H) * W := by
      symm
      rw [sub_mul, smul_mul_assoc, neg_mul, smul_neg, sub_eq_add_neg]
    _ = (X - a • H) * W := by rw [hY]

end

end EValuesFactorization
