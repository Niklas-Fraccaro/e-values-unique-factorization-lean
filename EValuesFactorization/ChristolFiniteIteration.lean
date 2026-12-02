import EValuesFactorization.ChristolIntegralStep
import Mathlib.Analysis.SpecificLimits.Basic

/-! A nonsoluble positive Gauss radius reaches the factorial threshold after finitely many descents. -/

noncomputable section

open scoped NNReal ENNReal Topology

namespace EValuesFactorization

/-- Iterating the pth power of a radius strictly below one crosses each
positive threshold in finitely many steps. -/
theorem exists_iterated_pow_le_of_lt_one {p : ℕ} (hp : 1 < p)
    {a b : ℝ≥0∞} (ha : a < 1) (hb : 0 < b) : ∃ n : ℕ, a ^ (p ^ n) ≤ b := by
  have h := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha).eventually (gt_mem_nhds hb)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  exact ⟨N, (hN _ (Nat.lt_pow_self hp).le).le⟩

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  [CharZero E] [CharZero K] [Fact (0 < (1 : ℝ≥0))] (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] K]
  [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] E] [IsBoundedSMul ℤ_[p] K] {d : ℕ}

set_option maxHeartbeats 1800000 in
/-- Both capped radii are raised to the iterated cover degree as long as
the preceding generic radii stay above the factorial threshold. -/
theorem exists_integralTateEulerSystem_frobenius_iterate
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t) (n : ℕ)
    (hAbove : ∀ j < n, (padicFactorialRadius p : ℝ≥0∞) <
      (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ (p ^ j)) :
    ∃ (S' : IntegralTateEulerSystem (K := K) p d) (t' : E) (ht' : IsGaussPoint (K := K) 1 t'),
      t' = t ^ (p ^ n) ∧
      min 1 (matrixPowerSeriesRadius S'.reduction) = (min 1 (matrixPowerSeriesRadius S.reduction)) ^ (p ^ n) ∧
      (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' S'.coefficient)) =
        (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ (p ^ n)) ∧
      (S.HasRationalResidue p → S'.HasRationalResidue p) := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
      refine ⟨S, t, ht, ?_, ?_, ?_, id⟩ <;> simp only [pow_zero, pow_one]
  | succ n ih =>
      obtain ⟨T, u, hu, htu, hOrd, hGen, hRat⟩ :=
        ih (fun j hj => hAbove j (hj.trans (Nat.lt_succ_self n)))
      have hu' : IsGaussPoint (K := K) 1 (u ^ p) := by
        simpa only [one_pow] using hu.pow hp.pos
      obtain ⟨T', hOrd', hGen', hRat'⟩ :=
        exists_integralTateEulerSystem_frobenius_with_rational_residue p T hζ hu hu' (by
          rw [hGen]
          exact hAbove n (Nat.lt_succ_self n))
      refine ⟨T', u ^ p, hu', ?_, ?_, ?_, fun h => hRat' (hRat h)⟩
      · rw [htu, pow_succ, pow_mul]
      · rw [hOrd', hOrd, ← pow_mul, pow_succ]
      · rw [hGen', hGen, ← pow_mul, pow_succ]

/-- A split p-integral regular-singular system whose unit Gauss radius is
strictly below one reaches the factorial threshold in finitely many steps. -/
theorem exists_integralTateEulerSystem_frobenius_until_threshold
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (hBelow : min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient)) < 1) :
    ∃ (n : ℕ) (S' : IntegralTateEulerSystem (K := K) p d) (t' : E) (ht' : IsGaussPoint (K := K) 1 t'),
      t' = t ^ (p ^ n) ∧
      min 1 (matrixPowerSeriesRadius S'.reduction) = (min 1 (matrixPowerSeriesRadius S.reduction)) ^ (p ^ n) ∧
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' S'.coefficient)) =
        (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ (p ^ n) ∧
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht' S'.coefficient)) ≤
        (padicFactorialRadius p : ℝ≥0∞) ∧
      (S.HasRationalResidue p → S'.HasRationalResidue p) := by
  classical
  have hp : p.Prime := Fact.out
  let a := min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))
  let ω : ℝ≥0∞ := padicFactorialRadius p
  have hω : 0 < ω := ENNReal.coe_pos.mpr (padicFactorialRadius_pos p)
  have hExists : ∃ n : ℕ, a ^ (p ^ n) ≤ ω := exists_iterated_pow_le_of_lt_one hp.one_lt hBelow hω
  let n := Nat.find hExists
  obtain ⟨T, u, hu, htu, hOrd, hGen, hRat⟩ :=
    exists_integralTateEulerSystem_frobenius_iterate p S hζ ht n fun j hj =>
      lt_of_not_ge (Nat.find_min hExists hj)
  exact ⟨n, T, u, hu, htu, hOrd, hGen, hGen.symm ▸ Nat.find_spec hExists, hRat⟩

/-- A fixed power comparison below the factorial threshold lifts to every
positive nonsoluble unit Gauss radius by finite Frobenius descent. -/
theorem capped_genericRadius_pow_le_capped_reductionRadius_of_terminal_bound
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (hRat : S.HasRationalResidue p)
    (hPos : 0 < min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient)))
    (hBelow : min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient)) < 1)
    (b : ℕ)
    (hTerminal : ∀ (T : IntegralTateEulerSystem (K := K) p d) {u : E}
      (hu : IsGaussPoint (K := K) 1 u), T.HasRationalResidue p →
      0 < min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu T.coefficient)) →
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu T.coefficient)) ≤
        (padicFactorialRadius p : ℝ≥0∞) →
      (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu T.coefficient))) ^ b ≤
        min 1 (matrixPowerSeriesRadius T.reduction)) :
    (min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient))) ^ b ≤
      min 1 (matrixPowerSeriesRadius S.reduction) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, T, u, hu, _, hOrd, hGen, hSmall, hTRat⟩ :=
    exists_integralTateEulerSystem_frobenius_until_threshold p S hζ ht hBelow
  have hn : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hMono := ENNReal.pow_right_strictMono hn
  have hPositive : 0 < min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu T.coefficient)) := by
    rw [hGen]
    simpa only [zero_pow hn] using hMono hPos
  have hT := hTerminal T hu (hTRat hRat) hPositive hSmall
  rw [hGen, hOrd, ← pow_mul, Nat.mul_comm (p ^ n), pow_mul] at hT
  exact hMono.le_iff_le.mp hT

/-- A uniform positive ordinary-radius bound for soluble regular-singular
systems upgrades to convergence up to one by unlimited Frobenius descent. -/
theorem capped_reductionRadius_eq_one_of_uniform_soluble_bound
    (S : IntegralTateEulerSystem (K := K) p d)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {t : E} (ht : IsGaussPoint (K := K) 1 t)
    (hRational : S.HasRationalResidue p)
    (hSoluble : min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht S.coefficient)) = 1)
    {c : ℝ≥0∞} (hc : 0 < c)
    (hUniform : ∀ (T : IntegralTateEulerSystem (K := K) p d) {u : E}
      (hu : IsGaussPoint (K := K) 1 u),
      T.HasRationalResidue p →
      min 1 (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix hu T.coefficient)) = 1 →
        c ≤ min 1 (matrixPowerSeriesRadius T.reduction)) :
    min 1 (matrixPowerSeriesRadius S.reduction) = 1 := by
  have hp : p.Prime := Fact.out
  apply le_antisymm (min_le_left _ _)
  by_contra! h
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  obtain ⟨n, hn⟩ := exists_iterated_pow_le_of_lt_one hp.one_lt h hb
  have hπ : (padicFactorialRadius p : ℝ≥0∞) < 1 := by exact_mod_cast padicFactorialRadius_lt_one p
  obtain ⟨T, u, hu, _, hOrd, hGen, hRat⟩ :=
    exists_integralTateEulerSystem_frobenius_iterate p S hζ ht n fun j _ => by
      rwa [hSoluble, one_pow]
  have hT := hUniform T hu (hRat hRational) (by rw [hGen, hSoluble, one_pow])
  rw [hOrd] at hT
  exact (not_le_of_gt hbc) (hT.trans hn)

end EValuesFactorization
