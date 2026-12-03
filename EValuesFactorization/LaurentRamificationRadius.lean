import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.PowerSeriesDownsamplingRadius
import Stage38FormalRamification

/-! Centered Laurent radii under formal ramification and integral shifts. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries PowerSeries ENNReal

namespace EValuesFactorization

@[simp] theorem laurentSeriesMap_stage38_laurentRamification {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (q : ℕ) (hq : q ≠ 0) (f : K⸨X⸩) :
    laurentSeriesMap φ (stage38_laurentRamification q hq f) =
      stage38_laurentRamification q hq (laurentSeriesMap φ f) := by
  apply HahnSeries.ext
  funext i
  rw [laurentSeriesMap_coeff]
  by_cases hi : i ∈ Set.range (stage38_exponentScale q)
  · obtain ⟨k, rfl⟩ := hi
    change φ ((stage38_laurentRamification q hq f).coeff ((q : ℤ) * k)) =
      (stage38_laurentRamification q hq (laurentSeriesMap φ f)).coeff ((q : ℤ) * k)
    rw [stage38_laurentRamification_coeff, stage38_laurentRamification_coeff,
      laurentSeriesMap_coeff]
  · rw [stage38_laurentRamification_coeff_outside q hq f i hi,
      stage38_laurentRamification_coeff_outside q hq (laurentSeriesMap φ f) i hi, map_zero]

variable {K : Type*} [NontriviallyNormedField K]

/-- Substituting `X^q` takes the `q`th root of the Laurent radius.
An additional integral Laurent monomial does not affect the radius. -/
theorem powerSeriesRadius_laurentPowerTail_shifted_ramification_pow
    (q : ℕ) (hq : q ≠ 0) (m : ℤ) (f : K⸨X⸩) :
    powerSeriesRadius (laurentPowerTail
      (single m (1 : K) * stage38_laurentRamification q hq f) 0) ^ q =
      powerSeriesRadius (laurentPowerTail f 0) := by
  let g := single m (1 : K) * stage38_laurentRamification q hq f
  let G := laurentPowerTail g m
  have hCoeff (i : ℕ) : PowerSeries.coeff K i G =
      (stage38_laurentRamification q hq f).coeff (i : ℤ) := by
    simp only [G, g, laurentPowerTail, PowerSeries.coeff_mk]
    rw [add_comm m, coeff_single_mul_add, one_mul]
  have hSupport (i : ℕ) (hi : ¬ q ∣ i) : PowerSeries.coeff K i G = 0 := by
    rw [hCoeff]
    apply stage38_laurentRamification_coeff_outside
    rintro ⟨k, hk⟩
    change (q : ℤ) * k = (i : ℤ) at hk
    have hd : (q : ℤ) ∣ (i : ℤ) := ⟨k, hk.symm⟩
    exact hi (by exact_mod_cast hd)
  have hDownsample : downsamplePowerSeries q G = laurentPowerTail f 0 := by
    apply PowerSeries.ext
    intro i
    rw [coeff_downsamplePowerSeries, hCoeff, laurentPowerTail, PowerSeries.coeff_mk,
      zero_add, Nat.cast_mul, stage38_laurentRamification_coeff]
  change powerSeriesRadius (laurentPowerTail g 0) ^ q = _
  rw [powerSeriesRadius_laurentPowerTail g 0 m]
  exact (powerSeriesRadius_downsample_of_support (Nat.pos_of_ne_zero hq) G hSupport).symm.trans
    (congrArg powerSeriesRadius hDownsample)

end EValuesFactorization
