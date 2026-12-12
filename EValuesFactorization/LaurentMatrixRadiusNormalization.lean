import EValuesFactorization.LaurentMatrixNormalization

/-! Finite Laurent frame changes preserve the centered convergence radius. -/

noncomputable section

open HahnSeries StrictEUnit Polynomial
open scoped LaurentSeries PowerSeries ENNReal

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι] [DecidableEq ι]

theorem matrixLaurentRadius_ofPowerSeries (A : Matrix ι ι K⟦X⟧) :
    matrixLaurentRadius ((ofPowerSeries ℤ K).mapMatrix A) = matrixPowerSeriesRadius A := by
  unfold matrixLaurentRadius matrixPowerSeriesRadius
  refine congrArg iInf (funext fun i => congrArg iInf (funext fun j => ?_))
  apply congrArg powerSeriesRadius
  apply PowerSeries.ext
  intro n
  change PowerSeries.coeff K n (laurentPowerTail (ofPowerSeries ℤ K (A i j)) 0) = _
  rw [laurentPowerTail, PowerSeries.coeff_mk, zero_add, ofPowerSeries_apply_coeff]

omit [Fintype ι] [DecidableEq ι] in
theorem powerSeriesRadius_laurentPowerTail_shift (m : ℤ) (f : K⸨X⸩) :
    powerSeriesRadius (laurentPowerTail (single m (1 : K) * f) 0) =
      powerSeriesRadius (laurentPowerTail f 0) := by
  have h : laurentPowerTail (single m (1 : K) * f) 0 = laurentPowerTail f (-m) := by
    apply PowerSeries.ext
    intro n
    simp only [laurentPowerTail, PowerSeries.coeff_mk, zero_add]
    rw [show (n : ℤ) = (-m + (n : ℤ)) + m by omega, coeff_single_mul_add, one_mul]
    congr 1
    omega
  rw [h, powerSeriesRadius_laurentPowerTail]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixLaurentRadius_single_smul (m : ℤ) (A : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius (single m (1 : K) • A) = matrixLaurentRadius A := by
  unfold matrixLaurentRadius
  exact congrArg iInf (funext fun i => congrArg iInf (funext fun j =>
    powerSeriesRadius_laurentPowerTail_shift m (A i j)))

theorem laurentPolynomialToSeries_comp_toLaurent {K : Type*} [Field K] :
    laurentPolynomialToSeries.toRingHom.comp (Polynomial.toLaurent (R := K)) =
      (ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom := by
  apply Polynomial.ringHom_ext
  · intro a
    change laurentPolynomialToSeries (Polynomial.toLaurent (Polynomial.C a)) =
      ofPowerSeries ℤ K (↑(Polynomial.C a) : K⟦X⟧)
    rw [Polynomial.toLaurent_C, Polynomial.coe_C, ofPowerSeries_C, LaurentPolynomial.C_eq_algebraMap,
      laurentPolynomialToSeries.commutes, LaurentSeries.algebraMap_apply]
  · change laurentPolynomialToSeries (Polynomial.toLaurent Polynomial.X) =
      ofPowerSeries ℤ K (↑(Polynomial.X : K[X]) : K⟦X⟧)
    rw [Polynomial.toLaurent_X, Polynomial.coe_X, ofPowerSeries_X]
    exact laurentPolynomialToSeries_single 1 1

/-- A single nonnegative coordinate power clears all negative degrees in a
finite Laurent matrix. -/
theorem exists_polynomialMatrix_of_laurent_shift {K : Type*} [Field K]
    (U : Matrix ι ι (LaurentPolynomial K)) :
    ∃ (m : ℕ) (Q : Matrix ι ι K[X]),
      (ofPowerSeries ℤ K).mapMatrix (Polynomial.coeToPowerSeries.ringHom.mapMatrix Q) =
        single (m : ℤ) (1 : K) • laurentPolynomialToSeries.toRingHom.mapMatrix U := by
  have hEntry (i j : ι) := LaurentPolynomial.exists_T_pow (U i j)
  choose n P hP using hEntry
  let m := (Finset.univ : Finset (ι × ι)).sup fun ij => n ij.1 ij.2
  let Q : Matrix ι ι K[X] := fun i j => P i j * Polynomial.X ^ (m - n i j)
  refine ⟨m, Q, Matrix.ext fun i j => ?_⟩
  let ψ : LaurentPolynomial K →+* K⸨X⸩ := laurentPolynomialToSeries.toRingHom
  let φ := ofPowerSeries ℤ K
  have hm : n i j ≤ m := Finset.le_sup (f := fun ij : ι × ι => n ij.1 ij.2) (Finset.mem_univ (i, j))
  have hEq : Polynomial.toLaurent (Q i j) = LaurentPolynomial.T (m : ℤ) * U i j := by
    change Polynomial.toLaurent (P i j * Polynomial.X ^ (m - n i j)) = _
    rw [map_mul, hP, Polynomial.toLaurent_X_pow, mul_assoc, ← LaurentPolynomial.T_add,
      ← Nat.cast_add, Nat.add_sub_of_le hm, mul_comm]
  change φ (↑(Q i j) : K⟦X⟧) = single (m : ℤ) 1 * ψ (U i j)
  have h := RingHom.congr_fun (laurentPolynomialToSeries_comp_toLaurent (K := K)) (Q i j)
  change ψ (Polynomial.toLaurent (Q i j)) = φ (↑(Q i j) : K⟦X⟧) at h
  have hT : ψ (LaurentPolynomial.T (m : ℤ)) = single (m : ℤ) 1 :=
    laurentPolynomialToSeries_single m 1
  rw [← h, hEq, ψ.map_mul, hT]

private theorem powerSeriesRadius_polynomial (P : K[X]) : powerSeriesRadius (P : K⟦X⟧) = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
  filter_upwards [Filter.eventually_ge_atTop (P.natDegree + 1)] with n hn
  apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)]

variable [IsUltrametricDist K]

/-- Left multiplication by a finite Laurent matrix can only increase the
common centered convergence radius. -/
theorem le_matrixLaurentRadius_mul_finiteLaurentMatrix
    (U : Matrix ι ι (LaurentPolynomial K)) (Y : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius Y ≤ matrixLaurentRadius (laurentPolynomialToSeries.toRingHom.mapMatrix U * Y) := by
  obtain ⟨m, P, hP⟩ := exists_polynomialMatrix_of_laurent_shift U
  obtain ⟨n, Z, hZ, hR⟩ := exists_matrixPowerSeries_of_laurent_shift Y
  let Q := Polynomial.coeToPowerSeries.ringHom.mapMatrix P
  let V := laurentPolynomialToSeries.toRingHom.mapMatrix U
  let Φ : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K⸨X⸩ := (ofPowerSeries ℤ K).mapMatrix
  have hQ : matrixPowerSeriesRadius Q = ⊤ := by
    apply top_unique
    refine le_iInf fun i => le_iInf fun j => ?_
    exact (powerSeriesRadius_polynomial (P i j)).symm ▸ le_top
  have hProd : Φ (Q * Z) = single ((m + n : ℕ) : ℤ) (1 : K) • (V * Y) := by
    change Φ Q = single (m : ℤ) 1 • V at hP
    change Φ Z = single (n : ℤ) 1 • Y at hZ
    rw [Φ.map_mul, hP, hZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, single_mul_single, Nat.cast_add, mul_one]
  calc
    matrixLaurentRadius Y = matrixPowerSeriesRadius Z := hR.symm
    _ ≤ matrixPowerSeriesRadius (Q * Z) := by
      have h := min_le_matrixPowerSeriesRadius_mul Q Z
      rwa [hQ, min_eq_right le_top] at h
    _ = matrixLaurentRadius (V * Y) := by
      rw [← matrixLaurentRadius_ofPowerSeries (Q * Z)]
      change matrixLaurentRadius (Φ (Q * Z)) = _
      rw [hProd, matrixLaurentRadius_single_smul]

/-- Finite Laurent-polynomial units preserve the centered Laurent radius exactly. -/
theorem matrixLaurentRadius_eq_of_finiteLaurentUnit_mul
    (U : (Matrix ι ι (LaurentPolynomial K))ˣ) (Y : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius (laurentPolynomialToSeries.toRingHom.mapMatrix
      (U : Matrix ι ι (LaurentPolynomial K)) * Y) = matrixLaurentRadius Y := by
  let ψ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ :=
    laurentPolynomialToSeries.toRingHom.mapMatrix
  let P : Matrix ι ι (LaurentPolynomial K) := U
  let Q : Matrix ι ι (LaurentPolynomial K) := ↑U⁻¹
  have hPQ : ψ Q * ψ P = 1 := by rw [← ψ.map_mul, show Q * P = 1 from U.inv_mul, ψ.map_one]
  have h := le_matrixLaurentRadius_mul_finiteLaurentMatrix Q (ψ P * Y)
  change matrixLaurentRadius (ψ P * Y) ≤ matrixLaurentRadius (ψ Q * (ψ P * Y)) at h
  rw [← mul_assoc, hPQ, one_mul] at h
  exact le_antisymm h (le_matrixLaurentRadius_mul_finiteLaurentMatrix P Y)

end EValuesFactorization
