import EValuesFactorization.TateLaurentTaylor
import EValuesFactorization.TatePolynomialTaylorSubstitution

/-! A Laurent analytic function with a regular Laurent expansion is analytic on the disk. -/

noncomputable section

open HahnSeries
open scoped NNReal LaurentSeries PowerSeries

namespace EValuesFactorization.TateDisk

variable {K A : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)] [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A]

/-- The coordinate localization of the Tate disk meets the formal
power-series ring exactly in the Tate disk. -/
theorem exists_tate_of_laurentTaylor_isPowerSeries
    (f : A) (F : K⟦X⟧) (hF : laurentTaylor r A f = ofPowerSeries ℤ K F) :
    ∃ a : TateDisk K r, algebraMap (TateDisk K r) A a = f ∧ taylor r a = F := by
  let e : A →+* K⸨X⸩ := laurentTaylor (K := K) r A
  let ι := algebraMap (TateDisk K r) A
  let σ := ofPowerSeries ℤ K
  let X : K⟦X⟧ := PowerSeries.X
  let x := coordinate (K := K) r
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj x f
  have hCoord : e (ι x) = σ X := by
    rw [show e (ι x) = powerToLaurentTaylor r x from laurentTaylor_algebraMap r A x,
      powerToLaurentTaylor_coordinate, show σ X = single 1 1 from ofPowerSeries_X]
  have hTaylor : taylor r g = X ^ n * F := by
    apply (ofPowerSeries_injective (Γ := ℤ) (R := K))
    change σ (taylor r g) = σ (X ^ n * F)
    have h := congrArg e hg
    change e (f * ι x ^ n) = e (ι g) at h
    rw [e.map_mul, e.map_pow, hCoord, hF,
      show e (ι g) = σ (taylor r g) from laurentTaylor_algebraMap r A g] at h
    rw [σ.map_mul, σ.map_pow, ← h, mul_comm]
  obtain ⟨a, ha⟩ := coordinate_pow_dvd_of_taylorCoeff_zero n g (fun j hj => by
    rw [hTaylor, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hj)])
  have haT : taylor r a = F := by
    apply mul_left_cancel₀ (pow_ne_zero n (PowerSeries.X_ne_zero (R := K)))
    have h := congrArg (taylor r) ha
    change taylor r g = taylor r (x ^ n * a) at h
    rw [hTaylor, map_mul, map_pow, show taylor r x = X from taylor_coordinate] at h
    exact h.symm
  refine ⟨a, laurentTaylor_injective (K := K) r A ?_, haT⟩
  rw [laurentTaylor_algebraMap, hF]
  change σ (taylor r a) = σ F
  rw [haT]

end EValuesFactorization.TateDisk
