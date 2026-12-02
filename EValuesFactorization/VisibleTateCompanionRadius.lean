import EValuesFactorization.CompletedGaussDerivative
import EValuesFactorization.LogTateGaussNorm
import EValuesFactorization.VisibleCompanionRadius
import Mathlib.Order.Interval.Set.Infinite

/-! Visible radii and rank-bounded slopes for a fixed scalar companion
equation with meromorphic coefficients on a centered Tate disk. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries
open EValuesFactorization.TateDisk

namespace EValuesFactorization

private theorem factorialRadius_le_one (p : ℕ) [Fact p.Prime] : padicFactorialRadius p ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold padicFactorialRadius
  exact NNReal.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
    (neg_nonpos.mpr (one_div_nonneg.mpr (sub_nonneg.mpr hpR)))

/-- The strict visible condition determines the capped factorial-normalized
companion radius in any bounded nonarchimedean differential field. -/
theorem min_differentialCompanionTaylorRadius_eq_of_visible
    {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {d : ℕ}
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (δ : F → F) (c : Fin (d + 1) → F)
    {ρ : ℝ≥0} (hρ : 0 < ρ) (hδ : ∀ a, ‖δ a‖₊ ≤ ρ⁻¹ * ‖a‖₊)
    (hVisible : min (ρ : ℝ≥0∞) (differentialCompanionTaylorRadius δ c) <
      (padicFactorialRadius p : ℝ≥0∞) * (ρ : ℝ≥0∞)) :
    ρ⁻¹ < differentialCompanionRate c ∧
    min (ρ : ℝ≥0∞) (differentialCompanionTaylorRadius δ c) =
      ((padicFactorialRadius p / differentialCompanionRate c : ℝ≥0) : ℝ≥0∞) := by
  have hω : (padicFactorialRadius p : ℝ≥0∞) ≤ 1 := by exact_mod_cast factorialRadius_le_one p
  have hCap : (padicFactorialRadius p : ℝ≥0∞) * (ρ : ℝ≥0∞) ≤ (ρ : ℝ≥0∞) := by
    simpa only [one_mul] using mul_le_mul_right' hω (ρ : ℝ≥0∞)
  have hRate : ρ⁻¹ < differentialCompanionRate c := by
    apply lt_of_not_ge
    intro h
    apply hVisible.not_le
    refine le_min hCap ?_
    rw [← ENNReal.coe_mul, ← div_inv_eq_mul (padicFactorialRadius p) ρ]
    exact factorial_div_le_differentialCompanionTaylorRadius p δ c (inv_pos.mpr hρ) le_rfl hδ h
  refine ⟨hRate, ?_⟩
  rw [differentialCompanionTaylorRadius_eq_of_lt p δ c hRate hδ, min_eq_right]
  apply le_trans _ hCap
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, div_eq_mul_inv]
  apply mul_le_mul_left'
  have hPos := (inv_pos.mpr hρ).trans hRate
  have h := (inv_le_inv₀ hPos (inv_pos.mpr hρ)).mpr hRate.le
  simpa only [inv_inv] using h

section Tate

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fact (0 < (1 : ℝ≥0))] {d : ℕ}

/-- Evaluate a centered unit-disk series at the Gauss point of the smaller disk. -/
def unitDiskEvalAtGauss (x : ℝ) :
    TateDisk K 1 →+* CompletedGaussField K (unitDiskGaussRadius_pos x) :=
  letI : Fact (0 < unitDiskGaussRadius x) := ⟨unitDiskGaussRadius_pos x⟩
  (evalGaussPoint (CompletedGaussField.isGaussPoint (unitDiskGaussRadius_pos x))).comp
    (restrict (unitDiskGaussRadius_le_one x))

omit [CompleteSpace K] in
theorem norm_unitDiskEvalAtGauss (x : ℝ) (f : TateDisk K 1) :
    ‖unitDiskEvalAtGauss x f‖ = unitDiskGaussNorm f x := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  letI : Fact (0 < r) := ⟨hr⟩
  let g : TateDisk K r := restrict (unitDiskGaussRadius_le_one x) f
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  change ‖evalGaussPoint ht g‖ = ‖g‖
  exact norm_evalGaussPoint ht g

/-- The coefficient of a meromorphic equation at the Gauss point, represented
by a numerator and a denominator in the centered unit Tate disk. -/
def unitDiskGaussFraction (x : ℝ) (P Q : TateDisk K 1) :
    CompletedGaussField K (unitDiskGaussRadius_pos x) :=
  unitDiskEvalAtGauss x P / unitDiskEvalAtGauss x Q

omit [CompleteSpace K] in
theorem norm_unitDiskGaussFraction (x : ℝ) (P Q : TateDisk K 1) :
    ‖unitDiskGaussFraction x P Q‖ = unitDiskGaussNorm P x / unitDiskGaussNorm Q x := by
  rw [unitDiskGaussFraction, norm_div, norm_unitDiskEvalAtGauss, norm_unitDiskEvalAtGauss]

/-- The common radius from the normalized companion recurrences, capped at
the underlying Gauss radius. The same coefficient fractions are used at every `x`. -/
def unitDiskTateCompanionCappedRadius (P Q : Fin (d + 1) → TateDisk K 1) (x : ℝ) : ℝ≥0∞ :=
  min (unitDiskGaussRadius x : ℝ≥0∞)
    (differentialCompanionTaylorRadius (completedGaussDerivative (unitDiskGaussRadius_pos x))
      (fun i => unitDiskGaussFraction x (P i) (Q i)))

/-- The largest coefficient rate for the fixed companion system at `x`. -/
def unitDiskTateCompanionRate (P Q : Fin (d + 1) → TateDisk K 1) (x : ℝ) : ℝ≥0 :=
  differentialCompanionRate (fun i => unitDiskGaussFraction x (P i) (Q i))

variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

omit [CompleteSpace K] in
/-- Below the factorial threshold, the capped companion radius is the
factorial factor divided by its largest coefficient rate. -/
theorem unitDiskTateCompanionCappedRadius_eq_of_visible (P Q : Fin (d + 1) → TateDisk K 1) (x : ℝ)
    (hVisible : unitDiskTateCompanionCappedRadius P Q x <
      (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞)) :
    (unitDiskGaussRadius x)⁻¹ < unitDiskTateCompanionRate P Q x ∧
    unitDiskTateCompanionCappedRadius P Q x =
      ((padicFactorialRadius p / unitDiskTateCompanionRate P Q x : ℝ≥0) : ℝ≥0∞) := by
  let r := unitDiskGaussRadius x
  let hr : 0 < r := unitDiskGaussRadius_pos x
  let E := CompletedGaussField K hr
  letI : NormedAlgebra ℚ_[p] E := completedGaussPadicNormedAlgebra p hr
  let c (i : Fin (d + 1)) : E := unitDiskGaussFraction x (P i) (Q i)
  let D : E → E := completedGaussDerivative hr
  change min (r : ℝ≥0∞) (differentialCompanionTaylorRadius D c) <
    (padicFactorialRadius p : ℝ≥0∞) * (r : ℝ≥0∞) at hVisible
  change r⁻¹ < differentialCompanionRate c ∧
    min (r : ℝ≥0∞) (differentialCompanionTaylorRadius D c) =
      ((padicFactorialRadius p / differentialCompanionRate c : ℝ≥0) : ℝ≥0∞)
  exact min_differentialCompanionTaylorRadius_eq_of_visible p D c hr (nnnorm_completedGaussDerivative_le hr) hVisible

/-- The visible log radius of a fixed meromorphic companion system is, locally,
one of finitely many affine functions indexed by a coefficient and two degrees. -/
theorem exists_log_unitDiskTateCompanionCappedRadius_affine_bound
    (P Q : Fin (d + 1) → TateDisk K 1) (hQ : ∀ i, Q i ≠ 0) {a b : ℝ} (hb : b < 0) :
    ∃ N : ℕ, ∀ x ∈ Set.Icc a b,
      unitDiskTateCompanionCappedRadius P Q x <
        (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞) →
      ∃ (i : Fin (d + 1)) (j k : Fin N),
        Real.log (unitDiskTateCompanionCappedRadius P Q x).toReal =
          (Real.log (padicFactorialRadius p : ℝ) -
            (Real.log ‖PowerSeries.coeff K j (taylor 1 (P i))‖ -
              Real.log ‖PowerSeries.coeff K k (taylor 1 (Q i))‖) /
                ((d + 1 - (i : ℕ) : ℕ) : ℝ)) +
          (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((d + 1 - (i : ℕ) : ℕ) : ℝ) * x := by
  classical
  have hBound (f : Fin (d + 1) → TateDisk K 1) (i : Fin (d + 1)) :
      ∃ N : ℕ, f i ≠ 0 → ∀ x ∈ Set.Icc a b, ∃ n < N,
        logUnitDiskGaussNorm (f i) x = Real.log ‖PowerSeries.coeff K n (taylor 1 (f i))‖ + (n : ℝ) * x := by
    by_cases h : f i = 0
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨N, hN⟩ := exists_logUnitDiskGaussNorm_affine_bound (f i) h (a := a) hb
      exact ⟨N, fun _ x hx => let ⟨n, hn, _, he⟩ := hN x hx; ⟨n, hn, he⟩⟩
  choose NP hNP using hBound P
  choose NQ hNQ using hBound Q
  let N := max (Finset.univ.sup NP) (Finset.univ.sup NQ)
  refine ⟨N, fun x hx hVisible => ?_⟩
  let ρ := unitDiskGaussRadius x
  let hρ : 0 < ρ := unitDiskGaussRadius_pos x
  let E := CompletedGaussField K hρ
  letI : NormedAlgebra ℚ_[p] E := completedGaussPadicNormedAlgebra p hρ
  let c (i : Fin (d + 1)) : E := unitDiskGaussFraction x (P i) (Q i)
  let s := differentialCompanionRate c
  obtain ⟨hRate, hFormula⟩ := min_differentialCompanionTaylorRadius_eq_of_visible
    p (completedGaussDerivative hρ) c hρ (nnnorm_completedGaussDerivative_le hρ) hVisible
  have hs : 0 < s := (zero_le (ρ⁻¹)).trans_lt hRate
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i : Fin (d + 1) => ‖c i‖₊ ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)))
  change s = _ at hi
  have hq : (0 : ℝ) < ((d + 1 - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hCi : c i ≠ 0 := by
    intro hz
    rw [hz, nnnorm_zero, NNReal.zero_rpow (one_div_ne_zero hq.ne')] at hi
    exact hs.ne' hi
  have hP : P i ≠ 0 := by
    intro hz
    apply hCi
    change unitDiskGaussFraction x (P i) (Q i) = 0
    rw [hz, unitDiskGaussFraction, map_zero, zero_div]
  obtain ⟨j, hj, hjLog⟩ := hNP i hP x hx
  obtain ⟨k, hk, hkLog⟩ := hNQ i (hQ i) x hx
  let jj : Fin N := ⟨j, hj.trans_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _))⟩
  let kk : Fin N := ⟨k, hk.trans_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))⟩
  have hLogNorm : Real.log ‖c i‖ = logUnitDiskGaussNorm (P i) x - logUnitDiskGaussNorm (Q i) x := by
    change Real.log ‖unitDiskGaussFraction x (P i) (Q i)‖ = _
    rw [norm_unitDiskGaussFraction, Real.log_div (unitDiskGaussNorm_pos _ hP x).ne'
      (unitDiskGaussNorm_pos _ (hQ i) x).ne']
    rfl
  have hLogRate : Real.log (s : ℝ) = (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)) * Real.log ‖c i‖ := by
    rw [hi, NNReal.coe_rpow, coe_nnnorm, Real.log_rpow (norm_pos_iff.mpr hCi)]
  refine ⟨i, jj, kk, ?_⟩
  change Real.log (min (ρ : ℝ≥0∞) (differentialCompanionTaylorRadius (completedGaussDerivative hρ) c)).toReal = _
  rw [hFormula, ENNReal.coe_toReal, NNReal.coe_div, Real.log_div (NNReal.coe_pos.mpr (padicFactorialRadius_pos p)).ne'
    (NNReal.coe_pos.mpr hs).ne', hLogRate, hLogNorm, hjLog, hkLog]
  dsimp only [jj, kk]
  ring

omit [Fact (0 < (1 : ℝ≥0))] in
private theorem exists_slope_of_finite_affine_cover {ι : Type*} [Finite ι]
    {a b m B : ℝ} (hab : a < b) (slope intercept : ι → ℝ)
    (hCover : ∀ x ∈ Set.Ioo a b, ∃ i, B + m * x = intercept i + slope i * x) :
    ∃ i, m = slope i := by
  classical
  by_contra! h
  let S (i : ι) : Set ℝ := {x | B + m * x = intercept i + slope i * x}
  have hSingle (i : ι) : (S i).Subsingleton := by
    intro x hx y hy
    change B + m * x = intercept i + slope i * x at hx
    change B + m * y = intercept i + slope i * y at hy
    have hProd : (m - slope i) * (x - y) = 0 := by
      calc
        _ = (B + m * x - (intercept i + slope i * x)) -
            (B + m * y - (intercept i + slope i * y)) := by ring
        _ = _ := by rw [hx, hy, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (sub_ne_zero.mpr (h i)))
  have hFinite : (⋃ i, S i).Finite := Set.finite_iUnion fun i => (hSingle i).finite
  apply (Set.Ioo_infinite hab) (hFinite.subset ?_)
  intro x hx
  exact Set.mem_iUnion.mpr (hCover x hx)

/-- A visible log-affine interval for the fixed meromorphic companion system
has a rational slope whose denominator is at most the order of the equation. -/
theorem visible_log_unitDiskTateCompanionCappedRadius_affine_slope
    (P Q : Fin (d + 1) → TateDisk K 1) (hQ : ∀ i, Q i ≠ 0) {a b slope intercept : ℝ}
    (hab : a < b) (hb : b < 0)
    (hVisible : ∀ x ∈ Set.Ioo a b, unitDiskTateCompanionCappedRadius P Q x <
      (padicFactorialRadius p : ℝ≥0∞) * (unitDiskGaussRadius x : ℝ≥0∞))
    (hAffine : ∀ x ∈ Set.Ioo a b,
      Real.log (unitDiskTateCompanionCappedRadius P Q x).toReal = intercept + slope * x) :
    ∃ (m : ℤ) (q : ℕ), 0 < q ∧ q ≤ d + 1 ∧ slope = (m : ℝ) / q := by
  obtain ⟨N, hN⟩ := exists_log_unitDiskTateCompanionCappedRadius_affine_bound p P Q hQ (a := a) hb
  let ι := Fin (d + 1) × Fin N × Fin N
  let q (j : ι) := d + 1 - (j.1 : ℕ)
  let m (j : ι) : ℤ := ((j.2.2 : ℕ) : ℤ) - ((j.2.1 : ℕ) : ℤ)
  let ms (j : ι) : ℝ := (m j : ℝ) / (q j : ℝ)
  let B (j : ι) := Real.log (padicFactorialRadius p : ℝ) -
    (Real.log ‖PowerSeries.coeff K j.2.1 (taylor 1 (P j.1))‖ -
      Real.log ‖PowerSeries.coeff K j.2.2 (taylor 1 (Q j.1))‖) / (q j : ℝ)
  obtain ⟨j, hj⟩ := exists_slope_of_finite_affine_cover hab ms B (m := slope) (B := intercept) (fun x hx => by
    obtain ⟨i, n, k, hk⟩ := hN x ⟨hx.1.le, hx.2.le⟩ (hVisible x hx)
    exact ⟨⟨i, n, k⟩, by simpa only [B, ms, m, q, Int.cast_sub, Int.cast_natCast] using (hAffine x hx).symm.trans hk⟩)
  exact ⟨m j, q j, Nat.sub_pos_of_lt j.1.isLt, Nat.sub_le _ _, hj⟩

end Tate

end EValuesFactorization
