import EValuesFactorization.RationalFourierOrdinaryCoordinate
import EValuesFactorization.RegularEulerClearing
import IntegralRationalMatrixClearing

/-! Clear the rational Fourier Euler system in the same formal gauge used for its coefficients. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] {d : ℕ}

local notation "ι" => Fin d
local notation "S" => LaurentSeries K
local notation "F" => RatFunc K

theorem ordinaryLaurentExpansion_polynomial (p : K[X]) :
    ordinaryLaurentExpansion (algebraMap K[X] F p) = ofPowerSeries ℤ K (p : K⟦X⟧) :=
  (RatFunc.coeAlgHom K).commutes p

/-- A Laurent prefactor of the rational Euler connection has a normalized
power-series gauge with a polynomial clearing invertible at the center. -/
theorem exists_regularClearedEuler_of_rationalLaurentFrame
    (A : Matrix ι ι F) (V : (Matrix ι ι S)ˣ) (M : Matrix ι ι K)
    (hV : V.val.map laurentEuler + V.val * (HahnSeries.C : K →+* S).mapMatrix M =
      A.map ordinaryLaurentExpansion * V.val) :
    ∃ (L : (Matrix ι ι (LaurentPolynomial K))ˣ) (Z : (Matrix ι ι K⟦X⟧)ˣ)
      (T : K[X]) (U : Matrix ι ι K[X]), T.coeff 0 ≠ 0 ∧
      (PowerSeries.constantCoeff K).mapMatrix Z.val = 1 ∧
      V.val = laurentPolynomialToSeries.toRingHom.mapMatrix L.val * (ofPowerSeries ℤ K).mapMatrix Z.val ∧
      ((T : K⟦X⟧) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
        Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) ∧
      ∃ (S₀ : K[X]) (U₀ W₀ : Matrix ι ι K[X]), S₀ ≠ 0 ∧
        (∀ i j, algebraMap K[X] F (U₀ i j) = algebraMap K[X] F S₀ * A i j) ∧
        S₀ = Polynomial.X ^ S₀.natTrailingDegree * T ∧
        W₀ = (Polynomial.X : K[X]) ^ S₀.natTrailingDegree • U ∧
        Polynomial.toLaurent S₀ • L.val.map finiteLaurentEuler + L.val * Polynomial.toLaurent.mapMatrix W₀ =
          Polynomial.toLaurent.mapMatrix U₀ * L.val := by
  obtain ⟨T, hT, U, hClear⟩ := exists_polynomial_matrix_clearing K d A
  have hA : ofPowerSeries ℤ K (T : K⟦X⟧) • A.map ordinaryLaurentExpansion =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U := by
    apply Matrix.ext
    intro i j
    have h := congrArg ordinaryLaurentExpansion (hClear i j)
    simpa only [map_mul, ordinaryLaurentExpansion_polynomial] using h.symm
  have hEquation : ofPowerSeries ℤ K (T : K⟦X⟧) •
      (V.val.map laurentEuler + V.val * (HahnSeries.C : K →+* S).mapMatrix M) =
        ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U * V.val := by
    rw [hV, ← Matrix.smul_mul, hA]
  obtain ⟨L, U', Z, hZ, hFactor, hZeq, hGauge⟩ :=
    exists_normalized_clearedLaurentEuler_equation T U V M hEquation
  have hUnit : IsUnit Z := by
    apply (Matrix.isUnit_iff_isUnit_det Z).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det, hZ, Matrix.det_one]
    exact isUnit_one
  obtain ⟨Z', hZ'⟩ := hUnit
  let W := Z'.val.map powerSeriesEuler + Z'.val * (PowerSeries.C K).mapMatrix M
  have hW : (T : K⟦X⟧) • W = Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Z'.val := by
    simpa only [W, hZ'] using hZeq
  obtain ⟨T', U'', hT', hTFactor, hUFactor, hEq⟩ :=
    exists_regularEulerClearing_of_powerSeriesUnit T hT U' Z' W hW
  exact ⟨L, Z', T', U'', hT', by rw [hZ', hZ], by rw [hZ']; exact hFactor, hEq,
    T, U, U', hT, hClear, hTFactor, hUFactor, hGauge⟩

end EValuesFactorization
