import EValuesFactorization.FrobeniusLocalRadius
import EValuesFactorization.AnalyticEulerGaugeDescent

/-! Radius comparison from affine descent of analytic matrix realizations. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem exists_nnreal_pow_eq {p : ℕ} (hp : p ≠ 0) (a : ℝ≥0) :
    ∃ b : ℝ≥0, b ^ p = a := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  refine ⟨a ^ (1 / (p : ℝ)), ?_⟩
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, div_mul_cancel₀ _ hp', NNReal.rpow_one]

/-- Comparing convergence on every test disk above a threshold gives the
power identity of the capped radii. -/
theorem capped_radius_eq_pow_of_local_comparisons_at_radius {p : ℕ} (hp : 0 < p)
    {a b : ℝ≥0∞} {ω r : ℝ≥0} (hω : (ω : ℝ≥0∞) < min (r : ℝ≥0∞) a)
    (hDown : ∀ s : ℝ≥0, ω < s → s ≤ r → (s : ℝ≥0∞) < a → (s : ℝ≥0∞) ^ p ≤ b)
    (hUp : ∀ s : ℝ≥0, ω < s → s ≤ r → (s : ℝ≥0∞) ^ p < b → (s : ℝ≥0∞) ≤ a) :
    min ((r : ℝ≥0∞) ^ p) b = (min (r : ℝ≥0∞) a) ^ p := by
  classical
  let A := min (r : ℝ≥0∞) a
  let B := min ((r : ℝ≥0∞) ^ p) b
  have hAr : A ≤ (r : ℝ≥0∞) := min_le_left _ _
  have hBr : B ≤ (r : ℝ≥0∞) ^ p := min_le_left _ _
  have hrTop : (r : ℝ≥0∞) ^ p < ⊤ := by rw [← ENNReal.coe_pow]; exact ENNReal.coe_lt_top
  have hAₚ : A ^ p ≤ (r : ℝ≥0∞) ^ p := pow_le_pow_left' hAr p
  have hRoot (u : ℝ≥0∞) (hu : u < ⊤) : ∃ s : ℝ≥0, (s : ℝ≥0∞) ^ p = u := by
    obtain ⟨s, hs⟩ := exists_nnreal_pow_eq hp.ne' u.toNNReal
    exact ⟨s, by rw [← ENNReal.coe_pow, hs, ENNReal.coe_toNNReal hu.ne]⟩
  have hMono : StrictMono (fun u : ℝ≥0∞ => u ^ p) :=
    fun _ _ h => ENNReal.pow_lt_pow_left h hp.ne'
  change B = A ^ p
  apply le_antisymm
  · by_contra! h
    obtain ⟨u, hAu, huB⟩ := exists_between h
    obtain ⟨s, hs⟩ := hRoot u (huB.trans_le hBr |>.trans hrTop)
    have hAs : A < (s : ℝ≥0∞) := hMono.lt_iff_lt.mp (hs ▸ hAu)
    have hsr : s ≤ r := by
      apply ENNReal.coe_le_coe.mp
      rw [← hMono.le_iff_le, hs]
      exact huB.le.trans hBr
    have hsω : ω < s := ENNReal.coe_lt_coe.mp (hω.trans hAs)
    have hsa := hUp s hsω hsr (hs ▸ huB.trans_le (min_le_right _ _))
    exact (not_le_of_gt hAs) (le_min (ENNReal.coe_le_coe.mpr hsr) hsa)
  · by_contra! h
    have hωp : (ω : ℝ≥0∞) ^ p < A ^ p := hMono hω
    obtain ⟨u, hBu, huA⟩ := exists_between (max_lt h hωp)
    obtain ⟨s, hs⟩ := hRoot u (huA.trans_le hAₚ |>.trans hrTop)
    have hsA : (s : ℝ≥0∞) < A := hMono.lt_iff_lt.mp (hs ▸ huA)
    have hsr : s ≤ r := ENNReal.coe_le_coe.mp (hsA.le.trans hAr)
    have hsω : ω < s := ENNReal.coe_lt_coe.mp (hMono.lt_iff_lt.mp
      (hs ▸ (le_max_right B ((ω : ℝ≥0∞) ^ p)).trans_lt hBu))
    have hsb := hDown s hsω hsr (hsA.trans_le (min_le_right _ _))
    have hsB : (s : ℝ≥0∞) ^ p ≤ B :=
      le_min (pow_le_pow_left' (ENNReal.coe_le_coe.mpr hsr) p) hsb
    exact (not_le_of_gt ((le_max_left B ((ω : ℝ≥0∞) ^ p)).trans_lt hBu)) (hs ▸ hsB)

theorem capped_radius_eq_pow_of_local_comparisons {p : ℕ} (hp : 0 < p)
    {a b : ℝ≥0∞} {ω : ℝ≥0} (hω : (ω : ℝ≥0∞) < min 1 a)
    (hDown : ∀ s : ℝ≥0, ω < s → s ≤ 1 → (s : ℝ≥0∞) < a → (s : ℝ≥0∞) ^ p ≤ b)
    (hUp : ∀ s : ℝ≥0, ω < s → s ≤ 1 → (s : ℝ≥0∞) ^ p < b → (s : ℝ≥0∞) ≤ a) :
    min 1 b = (min 1 a) ^ p := by
  simpa only [ENNReal.coe_one, one_pow] using
    capped_radius_eq_pow_of_local_comparisons_at_radius hp (r := 1) hω hDown hUp

namespace TateDisk

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {s : ℝ≥0} [Fact (0 < s)]

/-- Each strictly smaller disk has an analytic realization of a formal matrix. -/
theorem exists_taylorMapMatrix_eq_of_lt_radius (Y : Matrix ι ι K⟦X⟧)
    (hY : (s : ℝ≥0∞) < matrixPowerSeriesRadius Y) :
    ∃ A : Matrix ι ι (TateDisk K s), (taylor s).mapMatrix A = Y := by
  have h (i j : ι) := exists_taylor_eq_of_lt_powerSeriesRadius (Y i j)
    (hY.trans_le (matrixPowerSeriesRadius_le_entry Y i j))
  choose A hA using h
  exact ⟨A, Matrix.ext hA⟩

variable [CharZero K] {p : ℕ} [Fact p.Prime] [Fact (0 < s ^ p)] {ζ : K}

/-- Affine invariance characterizes analytic realizability after formal
Frobenius pullback of a matrix. -/
theorem exists_taylorMapMatrix_eq_iff_frobeniusAffineInvariant_pullback
    (hζ : IsPrimitiveRoot ζ p) (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (hst : s ≤ ‖t‖₊) (hDom : ‖(p : K)‖₊ * ‖t‖₊ ^ (p - 1) < s ^ (p - 1))
    (Y : Matrix ι ι K⟦X⟧) :
    (∃ B : Matrix ι ι (TateDisk K (s ^ p)), (taylor (s ^ p)).mapMatrix B = Y) ↔
      ∃ A : Matrix ι ι (TateDisk K s), (affineRootRotation hu hc).mapMatrix A = A ∧
        (taylor s).mapMatrix A = (formalPolynomialSubstitution (frobeniusLocalCoordinate p t)
          (coeff_zero_frobeniusLocalCoordinate p t)).toRingHom.mapMatrix Y := by
  have h (i j : ι) := exists_taylor_eq_iff_exists_frobeniusAffineInvariant_pullback
    hζ hu hc hst hDom (Y i j)
  constructor
  · rintro ⟨B, hB⟩
    have hA (i j : ι) := (h i j).mp ⟨B i j,
      congrArg (fun M : Matrix ι ι K⟦X⟧ => M i j) hB⟩
    choose A hFixed hA using hA
    exact ⟨A, Matrix.ext hFixed, Matrix.ext hA⟩
  · rintro ⟨A, hFixed, hA⟩
    have hB (i j : ι) := (h i j).mpr ⟨A i j,
      congrArg (fun M : Matrix ι ι (TateDisk K s) => M i j) hFixed,
      congrArg (fun M : Matrix ι ι K⟦X⟧ => M i j) hA⟩
    choose B hB using hB
    exact ⟨B, Matrix.ext hB⟩

end TateDisk
end EValuesFactorization
