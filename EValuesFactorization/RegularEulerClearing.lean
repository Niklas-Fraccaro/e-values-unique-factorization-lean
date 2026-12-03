import EValuesFactorization.ClearedLaurentEulerNormalization

/-! Normalize a rational Euler clearing at the center of a formal power-series frame. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- In a power-series gauge, the common power of the local coordinate in
the denominator also divides every numerator entry. -/
theorem exists_regularEulerClearing_of_powerSeriesUnit
    (T : K[X]) (hT : T ≠ 0) (U : Matrix ι ι K[X])
    (Z : (Matrix ι ι K⟦X⟧)ˣ) (W : Matrix ι ι K⟦X⟧)
    (hW : (T : K⟦X⟧) • W = Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) :
    ∃ (T' : K[X]) (U' : Matrix ι ι K[X]), T'.coeff 0 ≠ 0 ∧
      T = X ^ T.natTrailingDegree * T' ∧ U = (X : K[X]) ^ T.natTrailingDegree • U' ∧
      (T' : K⟦X⟧) • W = Polynomial.coeToPowerSeries.ringHom.mapMatrix U' * Z.val := by
  let r := T.natTrailingDegree
  let f : K[X] →+* K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom
  have hX : f (X : K[X]) = PowerSeries.X := Polynomial.coe_X
  have hXDiv : X ^ r ∣ T := X_pow_dvd_iff.mpr fun k hk =>
    coeff_eq_zero_of_lt_natTrailingDegree hk
  obtain ⟨T', hFactor⟩ := hXDiv
  have hFacPS : f T = PowerSeries.X ^ r * f T' := by
    rw [hFactor, map_mul, map_pow, hX]
  have hRegular : T'.coeff 0 ≠ 0 := by
    intro h0
    have hCoeff := congrArg (fun p : K[X] => p.coeff r) hFactor
    change T.coeff r = (X ^ r * T').coeff r at hCoeff
    rw [coeff_X_pow_mul', tsub_self, if_pos (le_refl r), h0] at hCoeff
    exact (coeff_natTrailingDegree_ne_zero.mpr hT) hCoeff
  let B := W * (Z⁻¹).val
  have hClear : f.mapMatrix U = f T • B := by
    have h := congrArg (fun A : Matrix ι ι K⟦X⟧ => A * (Z⁻¹).val) hW
    change (f T • W) * (Z⁻¹).val = (f.mapMatrix U * Z.val) * (Z⁻¹).val at h
    rw [Matrix.smul_mul, mul_assoc (f.mapMatrix U), Z.mul_inv, mul_one] at h
    exact h.symm
  have hUdiv (i j : ι) : X ^ r ∣ U i j := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have h := congrArg (fun A : Matrix ι ι K⟦X⟧ => A i j) hClear
    change f (U i j) = f T * B i j at h
    rw [hFacPS, mul_assoc] at h
    have hPowerDiv : PowerSeries.X ^ r ∣ f (U i j) := ⟨f T' * B i j, h⟩
    have hZero := PowerSeries.X_pow_dvd_iff.mp hPowerDiv k hk
    simpa only [f, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using hZero
  choose U' hU' using hUdiv
  have hUFactor : U = (X : K[X]) ^ r • Matrix.of U' := Matrix.ext hU'
  refine ⟨T', Matrix.of U', hRegular, hFactor, hUFactor, ?_⟩
  have hUF : f.mapMatrix U = ((PowerSeries.X : K⟦X⟧) ^ r) • f.mapMatrix (Matrix.of U') := by
    apply Matrix.ext
    intro i j
    change f (U i j) = PowerSeries.X ^ r * f (U' i j)
    rw [hU', map_mul, map_pow, hX]
  change f T • W = f.mapMatrix U * Z.val at hW
  rw [hFacPS, mul_smul, hUF, Matrix.smul_mul] at hW
  apply Matrix.ext
  intro i j
  have hEntry := congrArg (fun A : Matrix ι ι K⟦X⟧ => A i j) hW
  change PowerSeries.X ^ r * (f T' * W i j) =
    PowerSeries.X ^ r * (f.mapMatrix (Matrix.of U') * Z.val) i j at hEntry
  exact mul_left_cancel₀ (pow_ne_zero _ (PowerSeries.X_ne_zero (R := K))) hEntry

end EValuesFactorization
