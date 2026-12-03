import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.RationalFourierLocalGauge

/-! The Fourier rank criterion takes the formal gauges over the original coefficient field. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

local notation "F" => RatFunc K
local notation "S" => K⸨X⸩
local notation "SF" => F⸨X⸩
local notation "e" => (algebraMap K F)
local notation "ψ" => laurentSeriesMap e
local notation "C₀" => (HahnSeries.C : K →+* S)
local notation "CF" => (HahnSeries.C : F →+* SF)

private theorem baseChange_origin (p : LaurentPolynomial K) :
    ψ (laurentPolynomialToSeries p) =
      laurentPolynomialToSeries (mapLaurentPolynomialCoefficients e p) := by
  apply HahnSeries.ext
  funext n
  simp only [laurentSeriesMap_coeff, laurentPolynomialToSeries_coeff,
    mapLaurentPolynomialCoefficients_apply]

private theorem baseChange_infinity (p : LaurentPolynomial K) :
    ψ (laurentPolynomialToSeriesAtInfinity p) =
      laurentPolynomialToSeriesAtInfinity (mapLaurentPolynomialCoefficients e p) := by
  apply HahnSeries.ext
  funext n
  simp only [laurentSeriesMap_coeff, laurentPolynomialToSeriesAtInfinity_coeff,
    mapLaurentPolynomialCoefficients_apply]

private theorem baseChange_origin_derivative (f : S) :
    ψ (laurentOrdinaryDerivation f) = laurentOrdinaryDerivation (ψ f) := by
  change ψ (single (-1 : ℤ) (1 : K) * laurentEuler f) =
    single (-1 : ℤ) (1 : F) * laurentEuler (ψ f)
  rw [map_mul, laurentSeriesMap_single, map_one, laurentSeriesMap_euler]

private theorem baseChange_infinity_derivative (f : S) :
    ψ (laurentInfinityDerivation f) = laurentInfinityDerivation (ψ f) := by
  simp only [laurentInfinityDerivation_apply, map_neg, map_mul, laurentSeriesMap_single,
    map_one, laurentSeriesMap_euler]

/-- Formal gauges at zero and infinity over the original coefficient field
compute the generic rank after adjoining the independent Fourier parameter. -/
theorem rationalFourier_finrank_of_formalGauges
    (A : Matrix ι ι (LaurentPolynomial K)) (H₀ Hinf : (Matrix ι ι S)ˣ)
    (M₀ Minf : Matrix ι ι K) (Rinf : Matrix ι ι S)
    (hM₀ : ∀ n : ℤ, IsUnit (Matrix.scalar ι (n : K) + M₀))
    (hRinf : ∀ i j n, n ≤ 0 → (Rinf i j).coeff n = 0)
    (hG₀ : H₀.val * A.map (laurentPolynomialToSeries (k := K)) =
      H₀.val.map laurentOrdinaryDerivation + (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) * H₀.val)
    (hGinf : Hinf.val * A.map (laurentPolynomialToSeriesAtInfinity (K := K)) =
      Hinf.val.map laurentInfinityDerivation + ((C₀).mapMatrix Minf + Rinf) * Hinf.val) :
    FiniteDimensional F (RationalFourierSpace A) ∧
      Module.finrank F (RationalFourierSpace A) = Fintype.card ι := by
  let ψM : Matrix ι ι S →+* Matrix ι ι SF := (ψ).mapMatrix
  let P₀ := Units.map ψM.toMonoidHom H₀
  let Pinf := Units.map ψM.toMonoidHom Hinf
  have hC (M : Matrix ι ι K) : ψM ((C₀).mapMatrix M) = (CF).mapMatrix (M.map e) := by
    ext i j : 1
    simpa only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply] using laurentSeriesMap_C e (M i j)
  have hC₀ : ψM (single (-1 : ℤ) (1 : K) • (C₀).mapMatrix M₀) =
      single (-1 : ℤ) (1 : F) • (CF).mapMatrix (M₀.map e) := by
    ext i j : 1
    simp only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
    change ψ (single (-1 : ℤ) (1 : K) * C₀ (M₀ i j)) =
      single (-1 : ℤ) (1 : F) * CF (e (M₀ i j))
    rw [map_mul, laurentSeriesMap_single, map_one, laurentSeriesMap_C]
  have hMap₀ : ψM (A.map (laurentPolynomialToSeries (k := K))) =
      (rationalFourierMatrix A).map (laurentPolynomialToSeries (k := F)) := by
    ext i j : 1
    simpa only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, rationalFourierMatrix] using
      baseChange_origin (A i j)
  have hMapinf : ψM (A.map (laurentPolynomialToSeriesAtInfinity (K := K))) =
      (rationalFourierMatrix A).map (laurentPolynomialToSeriesAtInfinity (K := F)) := by
    ext i j : 1
    simpa only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, rationalFourierMatrix] using
      baseChange_infinity (A i j)
  have hD₀ : ψM (H₀.val.map laurentOrdinaryDerivation) = P₀.val.map laurentOrdinaryDerivation := by
    ext i j : 1
    simpa only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, P₀, Units.coe_map] using
      baseChange_origin_derivative (H₀.val i j)
  have hDinf : ψM (Hinf.val.map laurentInfinityDerivation) = Pinf.val.map laurentInfinityDerivation := by
    ext i j : 1
    simpa only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, Pinf, Units.coe_map] using
      baseChange_infinity_derivative (Hinf.val i j)
  refine rationalFourier_finrank_of_localGaugeEquations A P₀ Pinf (M₀.map e) Minf (ψM Rinf) ?_ ?_ ?_ ?_
  · intro n
    have hScalar : (e).mapMatrix (Matrix.scalar ι (n : K)) = Matrix.scalar ι (n : F) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    have hUnit : IsUnit (Matrix.scalar ι (n : F) + M₀.map e) := by
      simpa only [map_add, hScalar, RingHom.mapMatrix_apply] using (hM₀ n).map (e).mapMatrix
    have hMulVec (v : ι → F) : (Matrix.scalar ι (n : F) + M₀.map e) *ᵥ v =
        (fun i => (n : F) * v i) + (M₀.map e) *ᵥ v := by
      rw [Matrix.add_mulVec, Matrix.scalar_apply, Matrix.diagonal_const_mulVec] <;> rfl
    intro u v huv
    change (fun i => (n : F) * u i) + (M₀.map e) *ᵥ u =
      (fun i => (n : F) * v i) + (M₀.map e) *ᵥ v at huv
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hUnit)
    rw [hMulVec, hMulVec, huv]
  · intro i j n hn
    simp only [ψM, RingHom.mapMatrix_apply, Matrix.map_apply, laurentSeriesMap_coeff, hRinf i j n hn, map_zero]
  · have h := congrArg ψM hG₀
    rw [map_mul, map_add, hMap₀, hD₀, map_mul, hC₀] at h
    exact h
  · have h := congrArg ψM hGinf
    rw [map_mul, map_add, hMapinf, hDinf, map_mul, map_add, hC] at h
    exact h

end EValuesFactorization
