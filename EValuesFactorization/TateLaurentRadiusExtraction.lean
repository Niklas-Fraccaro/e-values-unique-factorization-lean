import EValuesFactorization.PowerSeriesGaugeRadius
import EValuesFactorization.TateLaurentTaylor

/-! Extracting ordinary convergence radii from ramified analytic Taylor expansions. -/

noncomputable section

open scoped NNReal ENNReal PowerSeries LaurentSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

/-- Selecting coefficients in an arithmetic progression rescales the guaranteed disk radius
by the step of the progression. A fixed coefficient offset contributes only a constant. -/
theorem pow_le_powerSeriesRadius_of_taylor_coeff
    (a : TateDisk K r) (f : K⟦X⟧) (m d : ℕ)
    (h : ∀ n : ℕ, PowerSeries.coeff K n f = PowerSeries.coeff K (m * n + d) (taylor r a)) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius f := by
  let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n f)
  have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr Fact.out
  have hCoeff (n : ℕ) : ‖F n‖ * ((r ^ m : ℝ≥0) : ℝ) ^ n ≤ ‖a‖ / (r : ℝ) ^ d := by
    change ‖FormalMultilinearSeries.ofScalars K (fun j => PowerSeries.coeff K j f) n‖ *
      ((r ^ m : ℝ≥0) : ℝ) ^ n ≤ _
    rw [FormalMultilinearSeries.ofScalars_norm, h n, NNReal.coe_pow, ← pow_mul]
    apply (le_div_iff₀ (pow_pos hr d)).mpr
    rw [mul_assoc, ← pow_add]
    exact weighted_taylor_coeff_le r a (m * n + d)
  exact F.le_radius_of_bound _ hCoeff

variable (A : Type*) [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A]

/-- Coefficients in the localized disk can be sampled at an arbitrary integral offset.
Clearing a single power of the coordinate reduces the estimate to the closed disk. -/
theorem pow_le_powerSeriesRadius_of_laurentTaylor_coeff
    (a : A) (f : K⟦X⟧) (m : ℕ) (s : ℤ)
    (h : ∀ n : ℕ, PowerSeries.coeff K n f = (laurentTaylor r A a).coeff ((m : ℤ) * n + s)) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius f := by
  let u := coordinate (K := K) r
  obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj (S := A) u a
  let N' := N + s.natAbs
  let b' := b * u ^ s.natAbs
  have hDen : a * algebraMap (TateDisk K r) A u ^ N' = algebraMap (TateDisk K r) A b' := by
    change a * algebraMap (TateDisk K r) A u ^ (N + s.natAbs) =
      algebraMap (TateDisk K r) A (b * u ^ s.natAbs)
    rw [pow_add, ← mul_assoc, hb, map_mul, map_pow]
  have hHahn : laurentTaylor r A a * HahnSeries.single (N' : ℤ) (1 : K) =
      powerToLaurentTaylor r b' := by
    have hMapped := congrArg (laurentTaylor (K := K) r A) hDen
    simpa only [map_mul, map_pow, laurentTaylor_algebraMap, u, powerToLaurentTaylor_coordinate,
      HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow] using hMapped
  have hNonneg : 0 ≤ s + (N' : ℤ) := by
    have hAbs : -(s.natAbs : ℤ) ≤ s := by omega
    change 0 ≤ s + ((N + s.natAbs : ℕ) : ℤ)
    omega
  let d := (s + (N' : ℤ)).toNat
  have hD : (d : ℤ) = s + (N' : ℤ) := Int.toNat_of_nonneg hNonneg
  apply pow_le_powerSeriesRadius_of_taylor_coeff b' f m d
  intro n
  rw [h n]
  have hIndex : ((m * n + d : ℕ) : ℤ) = ((m : ℤ) * n + s) + (N' : ℤ) := by
    push_cast
    rw [hD, add_assoc]
  calc
    _ = (laurentTaylor (K := K) r A a * HahnSeries.single (N' : ℤ) (1 : K)).coeff
        ((m * n + d : ℕ) : ℤ) := by
      rw [hIndex, HahnSeries.coeff_mul_single_add, mul_one]
    _ = (powerToLaurentTaylor r b').coeff ((m * n + d : ℕ) : ℤ) := by rw [hHahn]
    _ = _ := HahnSeries.ofPowerSeries_apply_coeff (taylor r b') _

/-- The nonnegative part of a Laurent expansion in its formal ordinary variable. -/
def nonnegativePowerPart (f : K⸨X⸩) : K⟦X⟧ :=
  PowerSeries.mk fun n => f.coeff n

/-- If the Taylor expansion of a localized analytic function is a ramified Laurent series,
the ordinary nonnegative part of that series has radius at least the downstairs radius. -/
theorem pow_le_powerSeriesRadius_of_formalLaurentExpand
    (a : A) (f : K⸨X⸩) {m : ℕ} (hm : 0 < m)
    (h : laurentTaylor r A a = formalLaurentExpand K m hm f) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius (nonnegativePowerPart f) := by
  apply pow_le_powerSeriesRadius_of_laurentTaylor_coeff A a _ m 0
  intro n
  rw [nonnegativePowerPart, PowerSeries.coeff_mk, h, add_zero, formalLaurentExpand_coeff_mul]

/-- Once a normalized analytic Laurent–log expression agrees formally with a ramified,
log-free Laurent series, its nonnegative ordinary coefficients attain the downstairs radius. -/
theorem pow_le_powerSeriesRadius_of_normalized_laurentLogTaylor
    (P : Polynomial A) (f : K⸨X⸩) {m : ℕ} (hm : 0 < m)
    (h : laurentLogTaylor r A P = RatFunc.C (formalLaurentExpand K m hm f)) :
    ((r ^ m : ℝ≥0) : ℝ≥0∞) ≤ powerSeriesRadius (nonnegativePowerPart f) := by
  have hPoly : Polynomial.map (laurentTaylor r A) P =
      Polynomial.C (formalLaurentExpand K m hm f) := by
    apply RatFunc.algebraMap_injective K⸨X⸩
    exact h
  have h₀ := congrArg (fun Q : Polynomial K⸨X⸩ => Q.coeff 0) hPoly
  change (Polynomial.map (laurentTaylor r A) P).coeff 0 =
    (Polynomial.C (formalLaurentExpand K m hm f)).coeff 0 at h₀
  rw [Polynomial.coeff_map, Polynomial.coeff_C_zero] at h₀
  exact pow_le_powerSeriesRadius_of_formalLaurentExpand A (P.coeff 0) f hm h₀

end EValuesFactorization.TateDisk
