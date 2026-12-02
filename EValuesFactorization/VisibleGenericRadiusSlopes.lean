import EValuesFactorization.VisibleGenericRadius
import EValuesFactorization.LogGaussNorm
import Mathlib.Order.Interval.Set.Infinite

/-! Affine branches and the rank bound on their denominators in the visible range. -/

noncomputable section

open Polynomial
open scoped NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

omit [IsUltrametricDist K] [CharZero K] in
private theorem exists_logGaussNorm_affine (P : K[X]) (hP : P ≠ 0) (x : ℝ) :
    ∃ j ∈ P.support, logGaussNorm P x = Real.log ‖P.coeff j‖ + (j : ℝ) * x := by
  obtain ⟨j, hj, he⟩ := P.support.exists_mem_eq_sup (Polynomial.support_nonempty.mpr hP)
    (fun j => ‖P.coeff j‖₊ * (Real.exp x).toNNReal ^ j)
  have hx := Real.exp_pos x
  have hjNorm : ‖P.coeff j‖ ≠ 0 := norm_ne_zero_iff.mpr (Polynomial.mem_support_iff.mp hj)
  refine ⟨j, hj, ?_⟩
  rw [logGaussNorm, gaussNNNorm, he, NNReal.coe_mul, coe_nnnorm, NNReal.coe_pow,
    Real.coe_toNNReal _ hx.le, Real.log_mul hjNorm (pow_ne_zero _ hx.ne'), Real.log_pow, Real.log_exp]

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
  (c : Fin (d + 1) → RatFunc K) (T : K[X]) (hT : T ≠ 0)
  (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
  (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
    algebraMap K[X] (RatFunc K) T * rationalCompanionMatrix c i j)

include hT hClear

/-- At any visible point, the log radius equals one of the affine functions
indexed by a coefficient and the degrees in its numerator and denominator. -/
theorem exists_log_gaussPointMatrixCappedRadius_eq_visible_affine (x : ℝ)
    (hVisible : gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x)) :
    ∃ (i : Fin (d + 1)) (j k : ℕ), j ∈ (c i).num.support ∧ k ∈ (c i).denom.support ∧
      Real.log (gaussPointMatrixCappedRadius T U x).toReal =
        (Real.log (padicFactorialRadius p : ℝ) -
          (Real.log ‖(c i).num.coeff j‖ - Real.log ‖(c i).denom.coeff k‖) /
            ((d + 1 - (i : ℕ) : ℕ) : ℝ)) +
        ((k : ℝ) - (j : ℝ)) / ((d + 1 - (i : ℕ) : ℕ) : ℝ) * x := by
  let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
  have hRate := inv_lt_gaussCompanionRate_of_visible p x c T hT U hClear hVisible
  have hs : 0 < gaussCompanionRate hr c := (zero_le _).trans_lt hRate
  obtain ⟨i, hCi, hi⟩ := exists_gaussCompanionRate_eq hr c hs
  obtain ⟨j, hj, hNum⟩ := exists_logGaussNorm_affine (c i).num (RatFunc.num_ne_zero hCi) x
  obtain ⟨k, hk, hDen⟩ := exists_logGaussNorm_affine (c i).denom (RatFunc.denom_ne_zero _) x
  have hNorm : 0 < (gaussRationalNNNorm hr (c i) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((_root_.map_ne_zero _).mpr hCi))
  have hLogRate : Real.log (gaussCompanionRate hr c : ℝ) =
      (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)) * logGaussRationalNorm (c i) x := by
    rw [hi, NNReal.coe_rpow, Real.log_rpow hNorm]
    rfl
  have hQuot := logGaussRationalNorm_quotient (c i).num (c i).denom (RatFunc.num_ne_zero hCi)
    (RatFunc.denom_ne_zero _) x
  rw [RatFunc.num_div_denom] at hQuot
  refine ⟨i, j, k, hj, hk, ?_⟩
  rw [gaussPointMatrixCappedRadius_eq_visible_companion_of_lt p x c T hT U hClear hVisible,
    ENNReal.coe_toReal, NNReal.coe_div, Real.log_div (NNReal.coe_pos.mpr (padicFactorialRadius_pos p)).ne'
      (NNReal.coe_pos.mpr hs).ne', hLogRate, hQuot, hNum, hDen]
  ring

/-- On any nonempty interval on which the smallest generic radius of a
rational companion system is visible and log-affine, the slope is rational
with denominator at most the rank. -/
theorem visible_log_gaussPointMatrixCappedRadius_affine_slope {a b slope intercept : ℝ} (hab : a < b)
    (hVisible : ∀ x ∈ Set.Ioo a b, gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (gaussPointMatrixCappedRadius T U x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q := by
  classical
  by_contra hNo
  let q (i : Fin (d + 1)) := d + 1 - (i : ℕ)
  let m (i : Fin (d + 1)) (j k : ℕ) := ((k : ℝ) - (j : ℝ)) / (q i : ℝ)
  let α (i : Fin (d + 1)) (j k : ℕ) := Real.log (padicFactorialRadius p : ℝ) -
    (Real.log ‖(c i).num.coeff j‖ - Real.log ‖(c i).denom.coeff k‖) / (q i : ℝ)
  let s (i : Fin (d + 1)) (j k : ℕ) : Set ℝ :=
    {x | intercept + slope * x = α i j k + m i j k * x}
  have hNe (i : Fin (d + 1)) (j k : ℕ) : slope ≠ m i j k := by
    intro he
    apply hNo
    refine ⟨(k : ℤ) - (j : ℤ), q i, Nat.sub_pos_of_lt i.isLt, Nat.sub_le _ _, ?_⟩
    simpa only [m, Int.cast_sub, Int.cast_natCast] using he
  have hSingle (i : Fin (d + 1)) (j k : ℕ) : (s i j k).Subsingleton := by
    intro x hx y hy
    change intercept + slope * x = α i j k + m i j k * x at hx
    change intercept + slope * y = α i j k + m i j k * y at hy
    have hProd : (slope - m i j k) * (x - y) = 0 := by
      calc
        _ = (intercept + slope * x - (α i j k + m i j k * x)) -
            (intercept + slope * y - (α i j k + m i j k * y)) := by ring
        _ = _ := by rw [hx, hy, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr (hNe i j k)))
  let S := ⋃ i : Fin (d + 1), ⋃ j ∈ (↑(c i).num.support : Set ℕ),
    ⋃ k ∈ (↑(c i).denom.support : Set ℕ), s i j k
  have hFinite : S.Finite := Set.finite_iUnion fun i =>
    (Finset.finite_toSet _).biUnion fun j _ => (Finset.finite_toSet _).biUnion fun k _ =>
      (hSingle i j k).finite
  have hCover : Set.Ioo a b ⊆ S := by
    intro x hx
    obtain ⟨i, j, k, hj, hk, he⟩ := exists_log_gaussPointMatrixCappedRadius_eq_visible_affine
      p c T hT U hClear x (hVisible x hx)
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion hj <| Set.mem_biUnion hk <|
      (hAffine x hx).symm.trans he⟩
  exact (Set.Ioo_infinite hab) (hFinite.subset hCover)

end EValuesFactorization
