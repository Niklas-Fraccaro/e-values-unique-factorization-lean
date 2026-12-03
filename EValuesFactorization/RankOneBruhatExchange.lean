import EValuesFactorization.RankOneDiagonal
import EValuesFactorization.RankOneWeylExchange

/-! Rank-one Bruhat exchange through the actual Weyl word and coroot. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 1000000 in
/-- The rank-one exchange relation holds in any finite matrix realization of
an sl₂-triple with integral diagonal Cartan weights. -/
theorem rankOneBruhatExchange (w : ι → ℤ) (E F : Mat)
    (ht : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F) (t : kˣ) :
    exp ((-↑t⁻¹ : k) • F) =
      exp ((-↑t : k) • E) * integralWeightDiagonal w t *
        (exp E * exp (-F) * exp E) * exp ((-↑t : k) • E) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (↑t : k) (by decide : 0 < 2)
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ha
    exact t.ne_zero ha.symm
  let r := Units.mk0 a ha₀
  have hr : r ^ 2 = t := Units.ext ha
  have hrZ : r ^ (2 : ℤ) = t := by simpa using hr
  have hrN : r ^ (-2 : ℤ) = t⁻¹ := by rw [zpow_neg, hrZ]
  let D : kˣ → Mat := integralWeightDiagonal w
  let E₁ := exp E
  let F₁ := exp (-F)
  let e := exp ((↑t : k) • E)
  let f := exp ((-↑t⁻¹ : k) • F)
  let W := E₁ * F₁ * E₁
  let V := e * f * e
  have hScaleE : D r * E₁ = e * D r := by
    simpa only [D, E₁, e, hrZ] using
      integralWeightDiagonal_mul_exp_of_lie w r E 2 hE (by simpa using ht.lie_h_e_smul k)
  have hWeightF :
      ⁅Matrix.diagonal (fun i => (w i : k)), -F⁆ = ((-2 : ℤ) : k) • (-F) := by
    simp only [lie_neg, ht.lie_lie_smul_f k, Int.cast_neg, Int.cast_ofNat, smul_neg, neg_smul]
  have hScaleF : D r * F₁ = f * D r := by
    simpa only [D, F₁, f, hrN, smul_neg, neg_smul] using
      integralWeightDiagonal_mul_exp_of_lie w r (-F) (-2) hF.neg hWeightF
  have hScale : D r * W = V * D r := by
    calc
      D r * W = (D r * E₁) * F₁ * E₁ := by dsimp [W]; noncomm_ring
      _ = e * (D r * F₁) * E₁ := by rw [hScaleE]; noncomm_ring
      _ = e * f * (D r * E₁) := by rw [hScaleF]; noncomm_ring
      _ = V * D r := by rw [hScaleE]; dsimp [V]; noncomm_ring
  have hW : W * D r⁻¹ = D r * W := by
    simpa only [D, inv_inv] using mul_integralWeightDiagonal_of_cartan_flip w W r⁻¹
      (rankOneWeylWord_mul_cartan _ E F ht hE hF)
  have hInv : D r * D r⁻¹ = 1 := by
    change integralWeightDiagonal w r * integralWeightDiagonal w r⁻¹ = 1
    rw [← integralWeightDiagonal_mul, mul_inv_cancel, integralWeightDiagonal_one]
  have hV : V = D t * W := by
    calc
      V = (V * D r) * D r⁻¹ := by rw [mul_assoc, hInv, mul_one]
      _ = (D r * W) * D r⁻¹ := by rw [← hScale]
      _ = (D r * D r) * W := by rw [mul_assoc, hW, ← mul_assoc]
      _ = D t * W := by
        change (integralWeightDiagonal w r * integralWeightDiagonal w r) * W = integralWeightDiagonal w t * W
        rw [← integralWeightDiagonal_mul, ← pow_two, hr]
  let b := exp ((-↑t : k) • E)
  have hb : b * e = 1 := by
    simpa only [b, e, neg_smul] using IsNilpotent.exp_neg_mul_exp_self (hE.smul (↑t : k))
  have he : e * b = 1 := by
    simpa only [b, e, neg_smul] using IsNilpotent.exp_mul_exp_neg_self (hE.smul (↑t : k))
  change f = b * D t * W * b
  calc
    f = (b * e) * f * (e * b) := by rw [hb, he, one_mul, mul_one]
    _ = b * V * b := by dsimp [V]; noncomm_ring
    _ = b * D t * W * b := by rw [hV, ← mul_assoc]

end

end EValuesFactorization
