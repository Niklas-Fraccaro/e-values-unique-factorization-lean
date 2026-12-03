import EValuesFactorization.RankOneBruhatExchange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The rank-one Gauss coordinates and their coroot multiplier. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra
open scoped Matrix

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "exp" => IsNilpotent.exp

set_option maxHeartbeats 1300000 in
private theorem rankOneGaussExchange_inverse (w : ι → ℤ) (E F : Mat)
    (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (a : k) (t u : kˣ) (hu : (u : k) = 1 - a / (t : k)) :
    exp (a • E) * exp ((-↑t⁻¹ : k) • F) =
      exp (((-↑t⁻¹ : k) / ↑u) • F) * integralWeightDiagonal w u * exp ((a / ↑u) • E) := by
  let x (c : k) := exp (c • E)
  let y (c : k) := exp (c • F)
  let D : kˣ → Mat := integralWeightDiagonal w
  let W : Mat := exp E * exp (-F) * exp E
  have hx (a b : k) : x a * x b = x (a + b) := by
    change exp (a • E) * exp (b • E) = exp ((a + b) • E)
    rw [add_smul, IsNilpotent.exp_add_of_commute
      (((Commute.refl E).smul_left a).smul_right b) (hE.smul a) (hE.smul b)]
  have hBruhat (v : kˣ) : y (-↑v⁻¹) = x (-↑v) * D v * W * x (-↑v) :=
    rankOneBruhatExchange w E F h hE hF v
  have hFlip : W * D u = D u⁻¹ * W :=
    mul_integralWeightDiagonal_of_cartan_flip w W u
      (rankOneWeylWord_mul_cartan _ E F h hE hF)
  have hScale (c : k) : D u * x c = x ((u : k) ^ 2 * c) * D u := by
    have hWeight : ⁅Matrix.diagonal (fun i => (w i : k)), c • E⁆ = ((2 : ℤ) : k) • (c • E) := by
      rw [lie_smul, h.lie_h_e_smul k, smul_comm c (2 : k) E]
      norm_num
    simpa only [D, x, zpow_ofNat, Units.val_pow_eq_pow_val, smul_smul] using
      integralWeightDiagonal_mul_exp_of_lie w u (c • E) 2 (hE.smul c) hWeight
  have hMove (c : k) : x c * D u = D u * x (c / (u : k) ^ 2) := by
    rw [hScale, ← mul_div_assoc, mul_div_cancel_left₀ c (pow_ne_zero _ u.ne_zero)]
  have hDiag : D (t * u) * D u⁻¹ = D t := by
    change integralWeightDiagonal w (t * u) * integralWeightDiagonal w u⁻¹ = _
    rw [← integralWeightDiagonal_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hCoeff : (-(↑t⁻¹ : k)) / (u : k) = -↑(t * u)⁻¹ := by
    simp [div_eq_mul_inv, mul_comm, Units.val_inv_eq_inv_val]
  have hFirst : a + -(t : k) = -(↑(t * u) : k) := by
    rw [Units.val_mul, hu]
    field_simp [t.ne_zero]
    <;> ring
  have hLast : -(↑(t * u) : k) / (u : k) ^ 2 + a / ↑u = -(t : k) := by
    calc
      _ = (a - (t : k)) / (u : k) := by
        rw [Units.val_mul]
        field_simp [u.ne_zero]
        <;> ring
      _ = _ := (div_eq_iff u.ne_zero).mpr (by rw [sub_eq_add_neg, hFirst, Units.val_mul, neg_mul])
  change x a * y (-↑t⁻¹) = y ((-↑t⁻¹ : k) / ↑u) * D u * x (a / ↑u)
  calc
    _ = x (a + -↑t) * D t * W * x (-↑t) := by
      rw [hBruhat t, ← hx]
      noncomm_ring
    _ = x (-↑(t * u)) * D t * W * x (-↑t) := by rw [hFirst]
    _ = x (-↑(t * u)) * D (t * u) * (W * D u) *
          (x (-↑(t * u) / (u : k) ^ 2) * x (a / ↑u)) := by
      rw [hFlip, hx, hLast]
      calc
        _ = x (-↑(t * u)) * (D (t * u) * D u⁻¹) * W * x (-↑t) := by rw [hDiag]
        _ = _ := by noncomm_ring
    _ = x (-↑(t * u)) * D (t * u) * W * x (-↑(t * u)) * D u * x (a / ↑u) := by
      calc
        _ = (x (-↑(t * u)) * D (t * u) * W) *
            (D u * x (-↑(t * u) / (u : k) ^ 2)) * x (a / ↑u) := by noncomm_ring
        _ = _ := by rw [← hMove, ← mul_assoc]
    _ = _ := by rw [← hBruhat, ← hCoeff]

/-- In the actual rank-one representation, the open Gauss exchange has
torus factor the coroot evaluated at the sum of one and the root parameters' product. -/
theorem rankOneGaussExchange (w : ι → ℤ) (E F : Mat)
    (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (a b : k) (u : kˣ) (hu : (u : k) = 1 + a * b) :
    exp (a • E) * exp (b • F) =
      exp ((b / ↑u) • F) * integralWeightDiagonal w u * exp ((a / ↑u) • E) := by
  by_cases hb : b = 0
  · subst b
    have he : u = 1 := Units.ext (by simpa using hu)
    subst u
    simp
  let t := -(Units.mk0 b hb)⁻¹
  have ht : (t : k) = -b⁻¹ := rfl
  have ht' : (-↑t⁻¹ : k) = b := by rw [Units.val_inv_eq_inv_val, ht, inv_neg, inv_inv, neg_neg]
  have hu' : (u : k) = 1 - a / (t : k) := by
    rw [hu, ht, div_eq_mul_inv, inv_neg, inv_inv, mul_neg, sub_neg_eq_add]
  simpa only [ht'] using rankOneGaussExchange_inverse w E F h hE hF a t u hu'

omit [IsAlgClosed k] in
set_option maxHeartbeats 850000 in
/-- The exchange is defined over the coefficients of the rank-one triple,
including when they lie in the function field of the big cell. -/
theorem rankOneGaussExchange_over_field (w : ι → ℤ) (E F : Mat)
    (h : IsSl2Triple (Matrix.diagonal (fun i => (w i : k))) E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (a b : k) (u : kˣ) (hu : (u : k) = 1 + a * b) :
    exp (a • E) * exp (b • F) =
      exp ((b / ↑u) • F) * integralWeightDiagonal w u * exp ((a / ↑u) • E) := by
  let L := AlgebraicClosure k
  let f := algebraMap k L
  let g : Mat →+* Matrix ι ι L := f.mapMatrix
  have hg : Function.Injective g := Matrix.map_injective f.injective
  let H : Mat := Matrix.diagonal (fun i => (w i : k))
  have hH : g H = Matrix.diagonal (fun i => (w i : L)) := by
    change (Matrix.diagonal _).map f = _
    rw [Matrix.diagonal_map f.map_zero]
    simp [f]
  have hLie (X Y : Mat) : g ⁅X, Y⁆ = ⁅g X, g Y⁆ := by
    simp only [Ring.lie_def, map_sub, map_mul]
  have ht : IsSl2Triple (g H) (g E) (g F) :=
    { h_ne_zero := fun hz => h.h_ne_zero (hg (hz.trans g.map_zero.symm))
      lie_e_f := (hLie E F).symm.trans (congrArg g h.lie_e_f)
      lie_h_e_nsmul := by rw [← hLie, h.lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := by rw [← hLie, h.lie_h_f_nsmul, map_neg, map_nsmul] }
  let v := Units.map f.toMonoidHom u
  have hv : (v : L) = 1 + f a * f b := by
    change f (u : k) = _
    rw [hu, map_add, map_one, map_mul]
  have hDiag : g (integralWeightDiagonal w u) = integralWeightDiagonal w v := by
    change (Matrix.diagonal _).map f = Matrix.diagonal _
    rw [Matrix.diagonal_map f.map_zero]
    exact congrArg Matrix.diagonal (funext fun i =>
      congrArg Units.val (map_zpow (Units.map f.toMonoidHom) u (w i)))
  have hExp (X : Mat) (hX : IsNilpotent X) (c : k) : g (exp (c • X)) = exp (f c • (g X)) := by
    rw [IsNilpotent.map_exp (hX.smul c) g]
    congr 1
    ext i j : 1
    exact f.map_mul c (X i j)
  apply hg
  simp only [map_mul, hExp E hE, hExp F hF, hDiag, map_div₀]
  exact rankOneGaussExchange w (g E) (g F) (hH ▸ ht) (hE.map g) (hF.map g) (f a) (f b) v hv

end
end EValuesFactorization
