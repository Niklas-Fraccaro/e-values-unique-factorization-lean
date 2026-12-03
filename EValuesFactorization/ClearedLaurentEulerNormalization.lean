import EValuesFactorization.LaurentMatrixRadiusNormalization
import EValuesFactorization.TateLaurentPolynomialEval
import FundamentalMatrixConstants

/-! A finite Laurent gauge normalizes a rational Euler frame with the same denominator. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A finite Laurent polynomial with regular formal expansion is an ordinary
polynomial. This identifies the numerator after a finite Laurent gauge. -/
theorem exists_polynomial_of_laurentPolynomialToSeries_isPowerSeries
    (p : LaurentPolynomial K) (f : K⟦X⟧)
    (h : laurentPolynomialToSeries p = ofPowerSeries ℤ K f) :
    ∃ q : K[X], Polynomial.toLaurent q = p ∧ (q : K⟦X⟧) = f := by
  let ψ : LaurentPolynomial K →+* K⸨X⸩ := laurentPolynomialToSeries.toRingHom
  let φ := ofPowerSeries ℤ K
  let X : K⟦X⟧ := PowerSeries.X
  have hψ (Q : K[X]) : ψ (Polynomial.toLaurent Q) = φ (Q : K⟦X⟧) :=
    RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) Q
  obtain ⟨n, Q, hQ⟩ := LaurentPolynomial.exists_T_pow p
  have hMon : ψ (LaurentPolynomial.T (n : ℤ)) = φ (X ^ n) := by
    change ψ (LaurentPolynomial.T (n : ℤ)) = ofPowerSeries ℤ K (PowerSeries.X ^ n)
    rw [ofPowerSeries_X_pow]
    exact laurentPolynomialToSeries_single n 1
  have hQF : (Q : K⟦X⟧) = X ^ n * f := by
    apply (ofPowerSeries_injective (Γ := ℤ) (R := K))
    change φ (Q : K⟦X⟧) = φ (X ^ n * f)
    rw [← hψ, hQ, ψ.map_mul, hMon, φ.map_mul]
    change laurentPolynomialToSeries p * φ (X ^ n) = φ (X ^ n) * φ f
    rw [h, mul_comm]
  obtain ⟨q, hq⟩ := (Polynomial.X_pow_dvd_iff (f := Q) (n := n)).mpr (fun j hj => by
    rw [← Polynomial.coeff_coe, hQF, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hj)])
  have hqF : (q : K⟦X⟧) = f := by
    apply mul_left_cancel₀ (pow_ne_zero n (PowerSeries.X_ne_zero (R := K)))
    have h' := congrArg (fun P : K[X] => (P : K⟦X⟧)) hq
    change (Q : K⟦X⟧) = ((Polynomial.X ^ n * q : K[X]) : K⟦X⟧) at h'
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hQF] at h'
    exact h'.symm
  refine ⟨q, laurentPolynomialToSeries_injective ?_, hqF⟩
  change ψ (Polynomial.toLaurent q) = laurentPolynomialToSeries p
  rw [hψ, hqF, h]

omit [DecidableEq ι] in
theorem euler_map_mul_laurent (P Z : Matrix ι ι K⸨X⸩) :
    (P * Z).map laurentEuler = P.map laurentEuler * Z + P * Z.map laurentEuler := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  change laurentEulerLinear (k := K) (∑ l, P i l * Z l j) = _
  simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul, Finset.sum_add_distrib]

set_option maxHeartbeats 1300000 in
/-- Finite Laurent normalization leaves the cleared denominator unchanged.
The new numerator is polynomial, the power-series frame is normalized, and
the residue remains the original constant matrix. -/
theorem exists_normalized_clearedLaurentEuler_equation_of_laurentNumerator
    (T : K[X]) (A : Matrix ι ι (LaurentPolynomial K)) (Y : (Matrix ι ι K⸨X⸩)ˣ)
    (M : Matrix ι ι K)
    (hY : ofPowerSeries ℤ K (T : K⟦X⟧) •
      ((Y : Matrix ι ι K⸨X⸩).map laurentEuler +
        (Y : Matrix ι ι K⸨X⸩) * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      laurentPolynomialToSeries.toRingHom.mapMatrix A *
        (Y : Matrix ι ι K⸨X⸩)) :
    ∃ (L : (Matrix ι ι (LaurentPolynomial K))ˣ) (U' : Matrix ι ι K[X]) (Z : Matrix ι ι K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      (Y : Matrix ι ι K⸨X⸩) =
        laurentPolynomialToSeries.toRingHom.mapMatrix (L : Matrix ι ι (LaurentPolynomial K)) *
          (ofPowerSeries ℤ K).mapMatrix Z ∧
      (T : K⟦X⟧) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
        Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Z ∧
      let P : Matrix ι ι (LaurentPolynomial K) := L
      Polynomial.toLaurent T • P.map finiteLaurentEuler + P * Polynomial.toLaurent.mapMatrix U' =
        A * P := by
  let τ : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  let φ := ofPowerSeries ℤ K
  let ψ : LaurentPolynomial K →+* K⸨X⸩ := laurentPolynomialToSeries.toRingHom
  let Φ : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K⸨X⸩ := φ.mapMatrix
  let Ψ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ := ψ.mapMatrix
  let T₀ := Polynomial.toLaurent T
  let t := φ (T : K⟦X⟧)
  let C₀ := (PowerSeries.C K).mapMatrix M
  let Cₗ := (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M
  obtain ⟨L, Z, hZ₀, hFactor⟩ := exists_normalized_powerSeries_of_laurentMatrix Y
  let P : Matrix ι ι (LaurentPolynomial K) := L
  let Pi : Matrix ι ι (LaurentPolynomial K) := ↑L⁻¹
  let D := P.map finiteLaurentEuler
  let B := Pi * (A * P - T₀ • D)
  let Pₗ := Ψ P
  let Zₗ := Φ Z
  have hT : ψ T₀ = t := RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) T
  have hGauge : T₀ • D + P * B = A * P := by
    have hPPi : P * Pi = 1 := L.mul_inv
    change T₀ • D + P * (Pi * (A * P - T₀ • D)) = _
    rw [← mul_assoc, hPPi, one_mul, ← add_sub_assoc, add_sub_cancel_left]
  have hDerivP : Ψ D = Pₗ.map laurentEuler := Matrix.ext fun i j =>
    laurentPolynomialToSeries_finiteLaurentEuler (P i j)
  have hDerivZ : Φ (Z.map powerSeriesEuler) = Zₗ.map laurentEuler :=
    Matrix.ext fun i j => ofPowerSeries_powerSeriesEuler (Z i j)
  have hC : Φ C₀ = Cₗ := Matrix.ext fun i j => ofPowerSeries_C (M i j)
  have hGaugeL : t • (Ψ D) + Pₗ * Ψ B = Ψ A * Pₗ := by
    have h := congrArg Ψ hGauge
    rw [Ψ.map_add (T₀ • D) (P * B), Ψ.map_mul P B, Ψ.map_mul A P] at h
    have hSmul : Ψ (T₀ • D) = t • Ψ D := Matrix.ext fun i j => by
      change ψ (T₀ * D i j) = t * ψ (D i j)
      rw [ψ.map_mul, hT]
    rw [hSmul] at h
    exact h
  have hOriginL : t • (Zₗ.map laurentEuler + Zₗ * Cₗ) = Ψ B * Zₗ := by
    have hInside :
        (Pₗ * Zₗ).map laurentEuler + (Pₗ * Zₗ) * Cₗ =
          Ψ D * Zₗ + Pₗ * (Zₗ.map laurentEuler + Zₗ * Cₗ) := by
      rw [euler_map_mul_laurent, ← hDerivP, mul_add, mul_assoc, add_assoc]
    have hLeft : t • ((Pₗ * Zₗ).map laurentEuler + (Pₗ * Zₗ) * Cₗ) =
        (t • Ψ D) * Zₗ + Pₗ * (t • (Zₗ.map laurentEuler + Zₗ * Cₗ)) := by
      rw [hInside, smul_add, Matrix.smul_mul, Matrix.mul_smul]
    change t • ((Y : Matrix ι ι K⸨X⸩).map laurentEuler + (Y : Matrix ι ι K⸨X⸩) * Cₗ) =
      Ψ A * (Y : Matrix ι ι K⸨X⸩) at hY
    have hFact : (Y : Matrix ι ι K⸨X⸩) = Pₗ * Zₗ := hFactor
    rw [hFact, hLeft, ← mul_assoc (Ψ A), ← hGaugeL, add_mul, mul_assoc] at hY
    exact (L.isUnit.map Ψ).mul_left_cancel (add_left_cancel hY)
  let Fbody := (T : K⟦X⟧) • (Z.map powerSeriesEuler + Z * C₀)
  have hBody : Φ Fbody = Ψ B * Zₗ := by
    have hSmul (N : Matrix ι ι K⟦X⟧) : Φ ((T : K⟦X⟧) • N) = t • Φ N :=
      Matrix.ext fun i j => φ.map_mul (T : K⟦X⟧) (N i j)
    change Φ ((T : K⟦X⟧) • (Z.map powerSeriesEuler + Z * C₀)) = _
    rw [hSmul, Φ.map_add, Φ.map_mul, hDerivZ, hC]
    exact hOriginL
  have hUnitZ : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hZ₀, Matrix.det_one]; exact isUnit_one))
  obtain ⟨V, hV⟩ := hUnitZ
  let Zi : Matrix ι ι K⟦X⟧ := ↑V⁻¹
  have hZZi : Z * Zi = 1 := hV ▸ V.mul_inv
  have hZiZ : Zi * Z = 1 := hV ▸ V.inv_mul
  let N := Fbody * Zi
  have hN : Φ N = Ψ B := by
    change Φ (Fbody * Zi) = Ψ B
    rw [Φ.map_mul, hBody, mul_assoc]
    change Ψ B * (Φ Z * Φ Zi) = Ψ B
    rw [← Φ.map_mul, hZZi, Φ.map_one, mul_one]
  have hEntry (i j : ι) : ∃ q : K[X], Polynomial.toLaurent q = B i j ∧ (q : K⟦X⟧) = N i j :=
    exists_polynomial_of_laurentPolynomialToSeries_isPowerSeries (B i j) (N i j)
      (congrArg (fun W : Matrix ι ι K⸨X⸩ => W i j) hN.symm)
  choose u hLa hTa using hEntry
  let U' : Matrix ι ι K[X] := u
  have hLa' : Polynomial.toLaurent.mapMatrix U' = B := Matrix.ext hLa
  have hTa' : τ.mapMatrix U' = N := Matrix.ext hTa
  refine ⟨L, U', Z, hZ₀, hFactor, ?_, ?_⟩
  · change Fbody = τ.mapMatrix U' * Z
    rw [hTa']
    change Fbody = (Fbody * Zi) * Z
    rw [mul_assoc, hZiZ, mul_one]
  · change T₀ • D + P * Polynomial.toLaurent.mapMatrix U' = A * P
    rw [hLa']
    exact hGauge

/-- Finite Laurent normalization leaves the cleared denominator unchanged. -/
theorem exists_normalized_clearedLaurentEuler_equation
    (T : K[X]) (U : Matrix ι ι K[X]) (Y : (Matrix ι ι K⸨X⸩)ˣ) (M : Matrix ι ι K)
    (hY : ofPowerSeries ℤ K (T : K⟦X⟧) •
      ((Y : Matrix ι ι K⸨X⸩).map laurentEuler +
        (Y : Matrix ι ι K⸨X⸩) * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U *
        (Y : Matrix ι ι K⸨X⸩)) :
    ∃ (L : (Matrix ι ι (LaurentPolynomial K))ˣ) (U' : Matrix ι ι K[X]) (Z : Matrix ι ι K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      (Y : Matrix ι ι K⸨X⸩) =
        laurentPolynomialToSeries.toRingHom.mapMatrix (L : Matrix ι ι (LaurentPolynomial K)) *
          (ofPowerSeries ℤ K).mapMatrix Z ∧
      (T : K⟦X⟧) • (Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) =
        Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Z ∧
      let P : Matrix ι ι (LaurentPolynomial K) := L
      Polynomial.toLaurent T • P.map finiteLaurentEuler + P * Polynomial.toLaurent.mapMatrix U' =
        Polynomial.toLaurent.mapMatrix U * P := by
  have hA : laurentPolynomialToSeries.toRingHom.mapMatrix (Polynomial.toLaurent.mapMatrix U) =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U :=
    Matrix.ext fun i j =>
      RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) (U i j)
  exact exists_normalized_clearedLaurentEuler_equation_of_laurentNumerator
    T (Polynomial.toLaurent.mapMatrix U) Y M (by rwa [hA])

end EValuesFactorization
