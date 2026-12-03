import EValuesFactorization.NumberFieldPadicCompletion
import EValuesFactorization.NumberFieldFinitePlaceIntegrality
import EValuesFactorization.RationalLaurentExpansionDenominators
import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.LaurentCoefficientMap

/-! Fixed rational Laurent multipliers preserve lower radius bounds at good places. -/

noncomputable section

open HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K]

/-- Away from finitely many places depending only on the rational factor,
a power-series radius lower bound through one persists in its Laurent product. -/
theorem exists_le_radius_of_rationalLaurentProduct (f : RatFunc K) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad, ∀ (Z : K⟦X⟧) (R : ℝ≥0∞), R ≤ 1 →
      R ≤ powerSeriesRadius (PowerSeries.map (finitePlacePadicEmbedding v) Z) →
      R ≤ powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v)
        (ordinaryLaurentExpansion f * ofPowerSeries ℤ K Z)) 0) := by
  classical
  obtain ⟨l, P, Q, a, hQ, ha, hExp⟩ := exists_normalizedRationalSeries_of_rationalLaurentExpansion f
  obtain ⟨D, hDpos, hIntegral⟩ := exists_denominator_of_normalizedRationalSeries P Q hQ a ha
  have hFinite := FinitePlace.mulSupport_finite (show (D : K) ≠ 0 from Nat.cast_ne_zero.mpr hDpos.ne')
  refine ⟨hFinite.toFinset, fun v hv Z R hR hZ => ?_⟩
  let F := FinitePlacePadicCompletion v
  let φ := finitePlacePadicEmbedding v
  let av := PowerSeries.map φ a
  let Zv := PowerSeries.map φ Z
  have hVD : v (D : K) = 1 := by
    by_contra h
    exact hv (hFinite.mem_toFinset.mpr h)
  have hD : ‖(D : F)‖ = 1 := by
    rw [← map_natCast φ]
    change ‖finitePlacePadicEmbedding v (D : K)‖ = _
    rw [norm_finitePlacePadicEmbedding]
    change (v (D : K)) ^ finitePlaceNormExponent v = 1
    rw [hVD, Real.one_rpow]
  have hAv (n : ℕ) : ‖PowerSeries.coeff F n av‖ ≤ 1 := by
    have h := (norm_finitePlacePadicEmbedding_le_one_iff v _).mpr
      ((isIntegral_iff_finitePlace_le_one _).mp (hIntegral n n le_rfl) v)
    change ‖φ (((D : K) ^ (n + 1)) * PowerSeries.coeff K n a)‖ ≤ 1 at h
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hD, one_pow, one_mul] at h
    simpa only [av, PowerSeries.coeff_map] using h
  have haRadius : 1 ≤ powerSeriesRadius av := by
    change (((1 : ℝ≥0) : ℝ≥0∞)) ≤
      (FormalMultilinearSeries.ofScalars F fun n => PowerSeries.coeff F n av).radius
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm F, NNReal.coe_one, one_pow, mul_one]
    exact hAv n
  have hRad := (le_min (hR.trans haRadius) hZ).trans (min_le_powerSeriesRadius_mul av Zv)
  let g := laurentSeriesMap φ (ordinaryLaurentExpansion f * ofPowerSeries ℤ K Z)
  have hMap : g = single (-(l : ℤ)) (1 : F) * ofPowerSeries ℤ F (av * Zv) := by
    dsimp only [g, av, Zv]
    rw [hExp, map_mul, map_mul, laurentSeriesMap_single, map_one, laurentSeriesMap_ofPowerSeries,
      laurentSeriesMap_ofPowerSeries, mul_assoc, ← map_mul]
  have hTail : laurentPowerTail g (-(l : ℤ)) = av * Zv := by
    apply PowerSeries.ext
    intro n
    simp only [laurentPowerTail, PowerSeries.coeff_mk, hMap]
    rw [add_comm, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]
  exact hRad.trans_eq ((congrArg powerSeriesRadius hTail).symm.trans (powerSeriesRadius_laurentPowerTail g _ _))

/-- The same finite exceptional set can be chosen for a fixed finite sum of
rational Laurent multipliers of power-series terms. -/
theorem exists_le_radius_of_sum_rationalLaurentProducts {ι : Type*} [Fintype ι]
    (f : ι → RatFunc K) :
    ∃ bad : Finset (FinitePlace K), ∀ v ∉ bad, ∀ (Z : ι → K⟦X⟧) (R : ℝ≥0∞), R ≤ 1 →
      (∀ i, R ≤ powerSeriesRadius (PowerSeries.map (finitePlacePadicEmbedding v) (Z i))) →
      R ≤ powerSeriesRadius (laurentPowerTail (laurentSeriesMap (finitePlacePadicEmbedding v)
        (∑ i, ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (Z i))) 0) := by
  classical
  choose bad hBad using fun i => exists_le_radius_of_rationalLaurentProduct (f i)
  refine ⟨Finset.univ.biUnion bad, fun v hv Z R hR hZ => ?_⟩
  let φ := finitePlacePadicEmbedding v
  let g (i : ι) := laurentSeriesMap φ (ordinaryLaurentExpansion (f i) * ofPowerSeries ℤ K (Z i))
  rw [map_sum]
  have hSum : laurentPowerTail (∑ i, g i) 0 = ∑ i, laurentPowerTail (g i) 0 := by
    apply PowerSeries.ext
    intro n
    simp only [laurentPowerTail, PowerSeries.coeff_mk, map_sum, HahnSeries.coeff_sum]
  change R ≤ powerSeriesRadius (laurentPowerTail (∑ i, g i) 0)
  rw [hSum]
  exact le_powerSeriesRadius_sum _ _ R fun i hi =>
    hBad i v (fun h => hv (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)) (Z i) R hR (hZ i)

end EValuesFactorization
