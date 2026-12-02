import EValuesFactorization.PadicFactorialRate
import EValuesFactorization.VisibleCompanionGrowth

/-! The exact radius in a cyclic basis when the leading coefficient rate
exceeds the scalar derivation bound. -/

noncomputable section

open scoped NNReal ENNReal

namespace EValuesFactorization

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {d : ℕ}

/-- The largest coefficient rate of a monic differential equation of order `d + 1`. -/
def differentialCompanionRate (c : Fin (d + 1) → F) : ℝ≥0 :=
  Finset.univ.sup fun i => ‖c i‖₊ ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ))

omit [IsUltrametricDist F] in
theorem differentialCompanionRate_weighted_le (c : Fin (d + 1) → F) {s : ℝ≥0}
    (hs : differentialCompanionRate c ≤ s) (i : Fin (d + 1)) :
    ‖c i‖₊ * s ^ (i : ℕ) ≤ s ^ (d + 1) := by
  let k := d + 1 - (i : ℕ)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hki : k + (i : ℕ) = d + 1 := Nat.sub_add_cancel i.isLt.le
  have hBound : ‖c i‖₊ ^ (1 / (k : ℝ)) ≤ s := (Finset.le_sup (Finset.mem_univ i)).trans hs
  have hPower : ‖c i‖₊ ≤ s ^ k := by
    have h := (NNReal.rpow_le_rpow_iff (x := ‖c i‖₊ ^ (1 / (k : ℝ))) (y := s) hk).mpr hBound
    rw [NNReal.rpow_self_rpow_inv hk.ne', NNReal.rpow_natCast] at h
    exact h
  calc
    _ ≤ s ^ k * s ^ (i : ℕ) := mul_le_mul_right' hPower _
    _ = _ := by rw [← pow_add, hki]

omit [IsUltrametricDist F] in
theorem exists_differentialCompanionRate_weighted_eq (c : Fin (d + 1) → F) :
    ∃ i : Fin (d + 1), ‖c i‖₊ * (differentialCompanionRate c) ^ (i : ℕ) =
      (differentialCompanionRate c) ^ (d + 1) := by
  classical
  let s := differentialCompanionRate c
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i : Fin (d + 1) => ‖c i‖₊ ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)))
  let k := d + 1 - (i : ℕ)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hki : k + (i : ℕ) = d + 1 := Nat.sub_add_cancel i.isLt.le
  change s = ‖c i‖₊ ^ (1 / (k : ℝ)) at hi
  have hPower : s ^ k = ‖c i‖₊ := by rw [← NNReal.rpow_natCast, hi, NNReal.rpow_self_rpow_inv hk.ne']
  exact ⟨i, by rw [← hPower, ← pow_add, hki]⟩

/-- Raw companion iterates in the coordinate basis. -/
def differentialCompanionCoefficient (δ : F → F) (c : Fin (d + 1) → F)
    (n : ℕ) (i j : Fin (d + 1)) : F :=
  (differentialCompanion δ c)^[n] (fun k => if k = j then 1 else 0) i

/-- The common radius before dividing the iterates by factorials. -/
def differentialCompanionRadius (δ : F → F) (c : Fin (d + 1) → F) : ℝ≥0∞ :=
  ⨅ i, ⨅ j, (FormalMultilinearSeries.ofScalars F
    (fun n => differentialCompanionCoefficient δ c n i j)).radius

omit [IsUltrametricDist F] in
private theorem nnnorm_ofScalars (a : ℕ → F) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars F a n‖₊ = ‖a n‖₊ :=
  NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm F a n)

/-- Any upper bound for both the derivative and the coefficient rate gives
a lower bound for the radius of all the iterates. -/
theorem inv_le_differentialCompanionRadius (δ : F → F) (c : Fin (d + 1) → F)
    {b s : ℝ≥0} (hs : 0 < s) (hbs : b ≤ s) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : differentialCompanionRate c ≤ s) : ((s⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      differentialCompanionRadius δ c := by
  refine le_iInf fun i => le_iInf fun j => ?_
  apply FormalMultilinearSeries.le_radius_of_bound_nnreal _ (s ^ (j : ℕ) / s ^ (i : ℕ))
  intro n
  rw [nnnorm_ofScalars, inv_pow, ← div_eq_mul_inv]
  have h₁ := differentialCompanion_iterate_weighted_le δ c (fun k => if k = j then (1 : F) else 0)
    hbs hδ (differentialCompanionRate_weighted_le c hc) (C := s ^ (j : ℕ))
    (fun k => by by_cases h : k = j <;> simp [h]) n i
  have h₂ : ‖differentialCompanionCoefficient δ c n i j‖₊ ≤
      (s ^ (j : ℕ) * s ^ n) / s ^ (i : ℕ) := (le_div_iff₀ (pow_pos hs _)).mpr h₁
  apply (div_le_iff₀ (pow_pos hs n)).mpr
  exact h₂.trans_eq (by simp only [div_eq_mul_inv]; ac_rfl)

/-- When the coefficient rate strictly exceeds the derivative bound it gives
the exact radius of the undivided iterates. -/
theorem differentialCompanionRadius_eq_inv_of_lt (δ : F → F) (c : Fin (d + 1) → F)
    {b : ℝ≥0} (hb : b < differentialCompanionRate c) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊) :
    differentialCompanionRadius δ c = ((differentialCompanionRate c)⁻¹ : ℝ≥0) := by
  classical
  let s := differentialCompanionRate c
  have hs : 0 < s := (zero_le b).trans_lt hb
  refine le_antisymm ?_ (inv_le_differentialCompanionRadius δ c hs hb.le hδ le_rfl)
  apply le_of_not_gt
  intro hRadius
  obtain ⟨r, hr, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hRadius
  have hr' : s⁻¹ < r := ENNReal.coe_lt_coe.mp hr
  let J := Finset.univ.filter fun i : Fin (d + 1) => ‖c i‖₊ * s ^ (i : ℕ) = s ^ (d + 1)
  obtain ⟨i, hi⟩ := exists_differentialCompanionRate_weighted_eq c
  have hJ : J.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := J.min' hJ
  have hj : ‖c j‖₊ * s ^ (j : ℕ) = s ^ (d + 1) := (Finset.mem_filter.mp (J.min'_mem hJ)).2
  have hAll := differentialCompanionRate_weighted_le c (le_refl s)
  have hlt : ∀ k < j, ‖c k‖₊ * s ^ (k : ℕ) < s ^ (d + 1) := by
    intro k hk
    refine lt_of_le_of_ne (hAll k) fun h => ?_
    exact (not_le_of_gt hk) (J.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
  have hBound (k : Fin (d + 1)) : ∃ C : ℝ≥0, ∀ n,
      ‖differentialCompanionCoefficient δ c n k j‖₊ * r ^ n ≤ C := by
    let f := FormalMultilinearSeries.ofScalars F (fun n => differentialCompanionCoefficient δ c n k j)
    have hFirst := iInf_le
      (fun i : Fin (d + 1) => ⨅ j : Fin (d + 1), (FormalMultilinearSeries.ofScalars F
        (fun n => differentialCompanionCoefficient δ c n i j)).radius) k
    have hSecond := iInf_le (fun j : Fin (d + 1) =>
      (FormalMultilinearSeries.ofScalars F (fun n => differentialCompanionCoefficient δ c n k j)).radius) j
    have hrf : (r : ℝ≥0∞) < f.radius := hR.trans_le (hFirst.trans hSecond)
    obtain ⟨C, -, hC⟩ := f.nnnorm_mul_pow_le_of_lt_radius hrf
    exact ⟨C, fun n => by simpa only [f, nnnorm_ofScalars] using hC n⟩
  choose C hC using hBound
  let M := Finset.univ.sup (fun k => C k * s ^ (k : ℕ))
  have hGrowth (n : ℕ) : s ^ (j : ℕ) * (s * r) ^ n ≤ M := by
    obtain ⟨k, hk⟩ := differentialCompanion_iterate_weighted_eq δ c hb hδ hAll hj hlt n
    change ‖differentialCompanionCoefficient δ c n k j‖₊ * s ^ (k : ℕ) = s ^ (j : ℕ) * s ^ n at hk
    calc
      _ = (‖differentialCompanionCoefficient δ c n k j‖₊ * r ^ n) * s ^ (k : ℕ) := by
        rw [mul_pow, ← mul_assoc, ← hk, mul_right_comm]
      _ ≤ C k * s ^ (k : ℕ) := mul_le_mul_right' (hC k n) _
      _ ≤ M := Finset.le_sup (f := fun k => C k * s ^ (k : ℕ)) (Finset.mem_univ k)
  have hsr : 1 < s * r := by
    have h := mul_lt_mul_of_pos_left hr' hs
    simpa [hs.ne'] using h
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / s ^ (j : ℕ)) hsr
  exact (not_lt_of_ge (hGrowth N)) (by
    rw [mul_comm]
    exact (div_lt_iff₀ (pow_pos hs _)).mp hN)

/-- The common radius after the factorial normalization of the Taylor coefficients. -/
def differentialCompanionTaylorRadius (δ : F → F) (c : Fin (d + 1) → F) : ℝ≥0∞ :=
  ⨅ i, ⨅ j, (FormalMultilinearSeries.ofScalars F
    (fun n => differentialCompanionCoefficient δ c n i j / (n.factorial : F))).radius

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

omit [IsUltrametricDist F] in
private theorem differentialCompanionTaylorRadius_eq_mul (δ : F → F) (c : Fin (d + 1) → F) :
    differentialCompanionTaylorRadius δ c =
      (padicFactorialRadius p : ℝ≥0∞) * differentialCompanionRadius δ c := by
  unfold differentialCompanionTaylorRadius differentialCompanionRadius
  have hω : (padicFactorialRadius p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (padicFactorialRadius_pos p).ne'
  simp_rw [radius_factorial_normalization_padic p F, ← ENNReal.mul_iInf_of_ne hω ENNReal.coe_ne_top]

/-- An upper bound for the derivative and coefficient rates also gives a
lower bound after factorial normalization. -/
theorem factorial_div_le_differentialCompanionTaylorRadius (δ : F → F) (c : Fin (d + 1) → F)
    {b s : ℝ≥0} (hs : 0 < s) (hbs : b ≤ s) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊)
    (hc : differentialCompanionRate c ≤ s) :
    ((padicFactorialRadius p / s : ℝ≥0) : ℝ≥0∞) ≤ differentialCompanionTaylorRadius δ c := by
  rw [differentialCompanionTaylorRadius_eq_mul p, div_eq_mul_inv, ENNReal.coe_mul]
  exact mul_le_mul_left' (inv_le_differentialCompanionRadius δ c hs hbs hδ hc) _

/-- In the range of visible coefficients, the exact Taylor radius is the
p-adic factorial radius divided by the largest coefficient rate. -/
theorem differentialCompanionTaylorRadius_eq_of_lt (δ : F → F) (c : Fin (d + 1) → F)
    {b : ℝ≥0} (hb : b < differentialCompanionRate c) (hδ : ∀ a, ‖δ a‖₊ ≤ b * ‖a‖₊) :
    differentialCompanionTaylorRadius δ c =
      ((padicFactorialRadius p / differentialCompanionRate c : ℝ≥0) : ℝ≥0∞) := by
  rw [differentialCompanionTaylorRadius_eq_mul p, differentialCompanionRadius_eq_inv_of_lt δ c hb hδ,
    div_eq_mul_inv, ENNReal.coe_mul]

end EValuesFactorization
