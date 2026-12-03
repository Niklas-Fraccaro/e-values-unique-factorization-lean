import EValuesFactorization.RationalLaurentProductDenominators
import EValuesFactorization.ClearedLaurentEulerGaussGauge

/-! Expand a Fourier frame row into fixed rational factors and normalized power series. -/

noncomputable section

open HahnSeries LaurentPolynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

local notation "PS" => PowerSeries K
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

theorem ordinaryLaurentExpansion_rationalEvalFiniteLaurent (p : LaurentPolynomial K) :
    ordinaryLaurentExpansion (rationalEvalFiniteLaurent p) = laurentPolynomialToSeries p := by
  have hX : ordinaryLaurentExpansion (RatFunc.X : F) = single (1 : ℤ) (1 : K) := RatFunc.coe_X
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n c =>
    rw [rationalEvalFiniteLaurent, LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, map_mul, ordinaryLaurentExpansion.commutes, map_zpow₀, hX, ← RatFunc.single_zpow,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, single_mul_single, zero_add, mul_one,
      ← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToSeries_single]

/-- In the normalized basis, a row of any logarithmic mode is a finite
sum of ordinary power-series entries times fixed rational functions. -/
theorem fourierFrameRow_eq_sum_rationalLaurentProducts
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (C : Matrix ι ι K) (j : ι) :
    let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
    (∑ i, ordinaryLaurentExpansion (r i) * (V * C.map (algebraMap K S)) i j) =
      ∑ a : ι × (ι × ι), ordinaryLaurentExpansion
        (r a.1 * rationalEvalFiniteLaurent (L a.1 a.2.2) * algebraMap K F (C a.2.1 j)) *
          ofPowerSeries ℤ K (Z a.2.2 a.2.1) := by
  dsimp only
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
    AlgHom.toRingHom_eq_coe, Finset.mul_sum, Finset.sum_mul, map_mul,
    ordinaryLaurentExpansion_rationalEvalFiniteLaurent, ordinaryLaurentExpansion.commutes]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  change ordinaryLaurentExpansion (r i) *
    (laurentPolynomialToSeries (L i k) * ofPowerSeries ℤ K (Z k l) * algebraMap K S (C l j)) =
    ordinaryLaurentExpansion (r i) * laurentPolynomialToSeries (L i k) *
      algebraMap K S (C l j) * ofPowerSeries ℤ K (Z k l)
  ring

/-- A fixed rational row and constant log-mode matrix preserve exponential
or subfactorial prefix bounds, up to a geometric multiplier. -/
theorem exists_denominator_of_fourierFrameRow
    (r : ι → F) (L : Matrix ι ι (LaurentPolynomial K)) (Z : Matrix ι ι PS)
    (C : Matrix ι ι K) (j : ι) :
    let V := laurentPolynomialToSeries.toRingHom.mapMatrix L * (ofPowerSeries ℤ K).mapMatrix Z
    let v : S := ∑ i, ordinaryLaurentExpansion (r i) * (V * C.map (algebraMap K S)) i j
    ∃ (l G : ℕ), 0 < G ∧ (∀ k < -(l : ℤ), v.coeff k = 0) ∧
      ∀ n D : ℕ, (∀ m ≤ n, ∀ i j, IsIntegral ℤ ((D : K) * PowerSeries.coeff K m (Z i j))) →
      ∀ m ≤ n, IsIntegral ℤ (((G : K) ^ (n + 1) * (D : K)) * v.coeff ((m : ℤ) - l)) := by
  dsimp only
  rw [fourierFrameRow_eq_sum_rationalLaurentProducts r L Z C j]
  obtain ⟨l, G, hG, hLower, hDen⟩ := exists_denominator_of_sum_rationalLaurentProducts
    (fun a : ι × (ι × ι) =>
      r a.1 * rationalEvalFiniteLaurent (L a.1 a.2.2) * algebraMap K F (C a.2.1 j))
    (fun a => Z a.2.2 a.2.1)
  exact ⟨l, G, hG, hLower, fun n D hZ => hDen n D (fun m hm a => hZ m hm a.2.2 a.2.1)⟩

end EValuesFactorization
