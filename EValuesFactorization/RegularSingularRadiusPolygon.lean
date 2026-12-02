import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The first nonsoluble affine segment gives the rank factor in the radius inequality. -/

noncomputable section

namespace EValuesFactorization

/-- A first log-radius slope below one, with denominator at most the rank,
gives the lower radius-defect estimate at the unit endpoint by concavity. -/
theorem le_neg_log_radius_of_concave_first_segment
    (f : ℝ → ℝ) {a b s : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hConcave : ConcaveOn ℝ (Set.Icc a 0) f)
    (hBreakpoint : f a = a) (hFirstSlope : f b = f a + s * (b - a)) (hs : s < 1)
    {d q : ℕ} (hq : 0 < q) (hqd : q ≤ d) (m : ℤ)
    (hRationalSlope : s = (m : ℝ) / q) :
    (-a) / (d : ℝ) ≤ -f 0 := by
  have ha : a < 0 := hab.trans_le hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqdR : (q : ℝ) ≤ d := by exact_mod_cast hqd
  have hmq : m < (q : ℤ) := by
    rw [hRationalSlope] at hs
    exact_mod_cast (div_lt_one hqR).mp hs
  have hm : (m : ℝ) ≤ (q : ℝ) - 1 := by
    exact_mod_cast (show m ≤ (q : ℤ) - 1 by omega)
  have hsQ : s ≤ 1 - 1 / (q : ℝ) := by
    rw [hRationalSlope, show (1 : ℝ) - 1 / q = ((q : ℝ) - 1) / q by
      field_simp [hqR.ne']]
    exact (div_le_div_iff_of_pos_right hqR).mpr hm
  have hsD : s ≤ 1 - 1 / (d : ℝ) :=
    hsQ.trans (sub_le_sub_left (one_div_le_one_div_of_le hqR hqdR) 1)
  have hSecant : slope f a 0 ≤ slope f a b :=
    hConcave.antitoneOn_slope_gt ⟨le_rfl, ha.le⟩ ⟨⟨hab.le, hb⟩, hab⟩ ⟨⟨ha.le, le_rfl⟩, ha⟩ hb
  have hsec : slope f a b = s := by
    rw [slope_def_field, hFirstSlope]
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne')).mpr
    ring
  rw [hsec, slope_def_field, hBreakpoint] at hSecant
  have hBound := (div_le_iff₀ (sub_pos.mpr ha)).mp hSecant
  have hRight := mul_le_mul_of_nonneg_right hsD (sub_nonneg.mpr ha.le)
  have hAlgebra : a + (1 - 1 / (d : ℝ)) * (0 - a) = a / (d : ℝ) := by ring
  have hF : f 0 ≤ a / (d : ℝ) := by linarith
  rw [neg_div]
  exact neg_le_neg hF

/-- A horizontal dilation of a log-radius graph carries the original
affine slope to the descended graph. -/
theorem affineSlope_of_power_reparameterization
    (f g : ℝ → ℝ) {a b slope intercept scale : ℝ} (hScale : 0 < scale)
    (hF : ∀ x ∈ Set.Ioo a b, f x = intercept + slope * x)
    (hG : ∀ x ∈ Set.Ioo a b, g (scale * x) = scale * f x) :
    ∀ y ∈ Set.Ioo (scale * a) (scale * b), g y = scale * intercept + slope * y := by
  intro y hy
  have hx : y / scale ∈ Set.Ioo a b :=
    ⟨(lt_div_iff₀ hScale).mpr (by simpa only [mul_comm] using hy.1),
      (div_lt_iff₀ hScale).mpr (by simpa only [mul_comm] using hy.2)⟩
  have he : scale * (y / scale) = y := by rw [mul_comm, div_mul_cancel₀ _ hScale.ne']
  rw [← he, hG _ hx, hF _ hx]
  ring

end EValuesFactorization
