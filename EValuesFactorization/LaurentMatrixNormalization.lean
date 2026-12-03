import EValuesFactorization.DworkMatrixPIDReduction
import EValuesFactorization.LaurentRegularSingularRadius
import LaurentLogSeriesEmbedding

/-! Normalizing an invertible formal Laurent frame by a finite Laurent matrix unit. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem laurentPolynomialToSeries_T (n : ℤ) :
    laurentPolynomialToSeries (LaurentPolynomial.T n : LaurentPolynomial K) = single n (1 : K) :=
  laurentPolynomialToSeries_single n 1

private theorem laurentPolynomialToSeries_C (a : K) :
    laurentPolynomialToSeries (LaurentPolynomial.C a) = ofPowerSeries ℤ K (PowerSeries.C K a) := by
  rw [LaurentPolynomial.C_eq_algebraMap, laurentPolynomialToSeries.commutes, ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private theorem mapMatrix_laurentPolynomialToSeries_C (M : Matrix ι ι K) :
    laurentPolynomialToSeries.toRingHom.mapMatrix (LaurentPolynomial.C.mapMatrix M) =
      (ofPowerSeries ℤ K).mapMatrix ((PowerSeries.C K).mapMatrix M) :=
  Matrix.ext fun i j => laurentPolynomialToSeries_C (M i j)

/-- Every power-series matrix of nonzero determinant factors into a finite
Laurent-polynomial unit on the left and a power-series unit on the right. -/
theorem exists_laurentPolynomialUnit_mul_powerSeriesUnit
    (H : Matrix ι ι K⟦X⟧) (hH : H.det ≠ 0) :
    ∃ (U : (Matrix ι ι (LaurentPolynomial K))ˣ) (Z : Matrix ι ι K⟦X⟧),
      IsUnit ((PowerSeries.constantCoeff K).mapMatrix Z) ∧
      (ofPowerSeries ℤ K).mapMatrix H =
        laurentPolynomialToSeries.toRingHom.mapMatrix (U : Matrix ι ι (LaurentPolynomial K)) *
          (ofPowerSeries ℤ K).mapMatrix Z := by
  let c := PowerSeries.constantCoeff K
  let φ : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K⸨X⸩ := (ofPowerSeries ℤ K).mapMatrix
  let ψ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ :=
    laurentPolynomialToSeries.toRingHom.mapMatrix
  let X : K⟦X⟧ := PowerSeries.X
  have hInduct (n : ℕ) (M : Matrix ι ι K⟦X⟧) (hM : ¬X ^ n ∣ M.det) :
      ∃ (U : (Matrix ι ι (LaurentPolynomial K))ˣ) (Z : Matrix ι ι K⟦X⟧),
        IsUnit (c.mapMatrix Z) ∧ φ M = ψ (U : Matrix ι ι (LaurentPolynomial K)) * φ Z := by
    induction n generalizing M with
    | zero => exact (hM (by simp)).elim
    | succ n ih =>
      by_cases h : c M.det = 0
      · have hDet : (c.mapMatrix M).det = 0 := (c.map_det M).symm.trans h
        obtain ⟨P, i, hi⟩ := exists_matrixUnit_mul_row_eq_zero_of_det_eq_zero (c.mapMatrix M) hDet
        let V := Units.map (PowerSeries.C K).mapMatrix.toMonoidHom P
        let W := Units.map LaurentPolynomial.C.mapMatrix.toMonoidHom P
        let V₀ : Matrix ι ι K⟦X⟧ := V
        let W₀ : Matrix ι ι (LaurentPolynomial K) := W
        have hV : φ V₀ = ψ W₀ := (mapMatrix_laurentPolynomialToSeries_C (P : Matrix ι ι K)).symm
        have hCV : c.mapMatrix V₀ = (P : Matrix ι ι K) :=
          Matrix.ext fun a b => PowerSeries.constantCoeff_C ((P : Matrix ι ι K) a b)
        have hRow (j : ι) : c ((V₀ * M) i j) = 0 := by
          change (c.mapMatrix (V₀ * M)) i j = 0
          rw [map_mul, hCV]
          exact hi j
        obtain ⟨L, hL, hDetL⟩ := exists_matrix_dividedRow (V₀ * M) X i fun j =>
          PowerSeries.X_dvd_iff.mpr (hRow j)
        have hUnitV : IsUnit V₀.det := Matrix.isUnits_det_units V
        have hSmall : ¬X ^ n ∣ L.det := by
          intro h'
          apply hM
          rw [← hUnitV.dvd_mul_left, ← Matrix.det_mul, hDetL, pow_succ']
          exact mul_dvd_mul_left _ h'
        obtain ⟨U, Z, hZ, hUZ⟩ := ih L hSmall
        let D := Matrix.diagonal (fun j => if j = i then (LaurentPolynomial.T 1 : LaurentPolynomial K) else 1)
        have hDUnit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (by
          simpa [D, Matrix.det_diagonal] using LaurentPolynomial.isUnit_T (R := K) 1)
        obtain ⟨B, hB⟩ := hDUnit
        have hD : ψ D = φ (Matrix.diagonal (fun j => if j = i then X else 1)) := by
          change D.map laurentPolynomialToSeries = (Matrix.diagonal (fun j => if j = i then X else 1)).map
            (ofPowerSeries ℤ K)
          rw [Matrix.diagonal_map (map_zero laurentPolynomialToSeries), Matrix.diagonal_map (map_zero (ofPowerSeries ℤ K))]
          apply congrArg Matrix.diagonal
          funext j
          by_cases hj : j = i
          · simp only [hj, if_pos, laurentPolynomialToSeries_T, X, ofPowerSeries_X]
          · simp only [hj, if_false, map_one]
        let Wᵢ : Matrix ι ι (LaurentPolynomial K) := ↑W⁻¹
        have hProd : ψ W₀ * φ M = ψ (B : Matrix ι ι (LaurentPolynomial K)) * φ L := by
          rw [← hV, ← φ.map_mul, hL, φ.map_mul, ← hD, hB]
        have hCancel : ψ Wᵢ * ψ W₀ = 1 := by rw [← ψ.map_mul, show Wᵢ * W₀ = 1 from W.inv_mul, ψ.map_one]
        refine ⟨W⁻¹ * B * U, Z, hZ, ?_⟩
        change φ M = ψ ((Wᵢ * (B : Matrix ι ι (LaurentPolynomial K))) *
          (U : Matrix ι ι (LaurentPolynomial K))) * φ Z
        rw [ψ.map_mul, ψ.map_mul, mul_assoc, mul_assoc, ← hUZ, ← hProd, ← mul_assoc, hCancel, one_mul]
      · have hUnit : IsUnit (c.mapMatrix M) := (Matrix.isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr ((c.map_det M) ▸ h))
        exact ⟨1, M, hUnit, by rw [Units.val_one, ψ.map_one, one_mul]⟩
  have hCoeff : ∃ n : ℕ, PowerSeries.coeff K n H.det ≠ 0 := by
    by_contra! h
    apply hH
    ext n
    rw [h n, map_zero]
  obtain ⟨n, hn⟩ := hCoeff
  exact hInduct (n + 1) H fun h => hn (PowerSeries.X_pow_dvd_iff.mp h n n.lt_succ_self)

/-- Any invertible formal Laurent frame is a finite Laurent-polynomial
unit times a power series frame normalized to the identity at zero. -/
theorem exists_normalized_powerSeries_of_laurentMatrix
    {L : Type*} [Field L] (Y : (Matrix ι ι L⸨X⸩)ˣ) :
    ∃ (U : (Matrix ι ι (LaurentPolynomial L))ˣ) (Z : Matrix ι ι L⟦X⟧),
      (PowerSeries.constantCoeff L).mapMatrix Z = 1 ∧
      (Y : Matrix ι ι L⸨X⸩) =
        laurentPolynomialToSeries.toRingHom.mapMatrix (U : Matrix ι ι (LaurentPolynomial L)) *
          (ofPowerSeries ℤ L).mapMatrix Z := by
  let y : Matrix ι ι L⸨X⸩ := Y
  let Φ : Matrix ι ι L⟦X⟧ →+* Matrix ι ι L⸨X⸩ := (ofPowerSeries ℤ L).mapMatrix
  let Ψ : Matrix ι ι (LaurentPolynomial L) →+* Matrix ι ι L⸨X⸩ :=
    laurentPolynomialToSeries.toRingHom.mapMatrix
  obtain ⟨m, hM⟩ := exists_map_laurentPowerTail_eq_shift y
  let M := y.map fun f => laurentPowerTail f (-(m : ℤ))
  let a := single (m : ℤ) (1 : L)
  let b := single (-(m : ℤ)) (1 : L)
  have hba : b * a = 1 := by simp [a, b, HahnSeries.single_mul_single, HahnSeries.single_zero_one]
  have hUnitA : IsUnit a := isUnit_of_mul_eq_one_right b a hba
  have hDet : M.det ≠ 0 := by
    intro h
    have h' := (ofPowerSeries ℤ L).map_det M
    rw [h, map_zero] at h'
    change 0 = (Φ M).det at h'
    change Φ M = a • y at hM
    rw [hM, Matrix.det_smul] at h'
    exact (mul_ne_zero (pow_ne_zero _ hUnitA.ne_zero) (Matrix.isUnits_det_units Y).ne_zero) h'.symm
  obtain ⟨P, W, hW, hPW⟩ := exists_laurentPolynomialUnit_mul_powerSeriesUnit M hDet
  obtain ⟨C, hC⟩ := hW
  let P₀ : Matrix ι ι (LaurentPolynomial L) := P
  let C₀ : Matrix ι ι L := C
  let Ci : Matrix ι ι L := ↑C⁻¹
  let Cₚ := Units.map LaurentPolynomial.C.mapMatrix.toMonoidHom C
  let U₀ : Matrix ι ι (LaurentPolynomial L) := Cₚ
  let Z := (PowerSeries.C L).mapMatrix Ci * W
  have hComp (A : Matrix ι ι L) :
      (PowerSeries.constantCoeff L).mapMatrix ((PowerSeries.C L).mapMatrix A) = A :=
    Matrix.ext fun i j => PowerSeries.constantCoeff_C (A i j)
  have hZ : (PowerSeries.constantCoeff L).mapMatrix Z = 1 := by
    change (PowerSeries.constantCoeff L).mapMatrix ((PowerSeries.C L).mapMatrix Ci * W) = 1
    rw [map_mul, hComp, ← hC]
    exact C.inv_mul
  have hCZ : Ψ U₀ * Φ Z = Φ W := by
    have hConst : Ψ U₀ = Φ ((PowerSeries.C L).mapMatrix C₀) := mapMatrix_laurentPolynomialToSeries_C C₀
    rw [hConst]
    change Φ ((PowerSeries.C L).mapMatrix C₀) * Φ ((PowerSeries.C L).mapMatrix Ci * W) = Φ W
    rw [← Φ.map_mul, ← mul_assoc, ← map_mul, show C₀ * Ci = 1 from C.mul_inv, map_one, one_mul]
  let s := (LaurentPolynomial.isUnit_T (R := L) (-(m : ℤ))).unit
  let S := Units.map (Matrix.scalar ι : LaurentPolynomial L →+* Matrix ι ι (LaurentPolynomial L)).toMonoidHom s
  let S₀ : Matrix ι ι (LaurentPolynomial L) := S
  have hs : (s : LaurentPolynomial L) = LaurentPolynomial.T (-(m : ℤ)) := IsUnit.unit_spec _
  have hS : Ψ S₀ = Matrix.diagonal (fun _ => b) := by
    change (Matrix.scalar ι (s : LaurentPolynomial L)).map laurentPolynomialToSeries = _
    rw [Matrix.scalar_apply, Matrix.diagonal_map (map_zero laurentPolynomialToSeries), hs,
      laurentPolynomialToSeries_T]
  have hUndo : Ψ S₀ * Φ M = y := by
    change Φ M = a • y at hM
    rw [hS, hM, ← Matrix.smul_eq_diagonal_mul, smul_smul, hba, one_smul]
  refine ⟨S * P * Cₚ, Z, hZ, ?_⟩
  change y = Ψ ((S₀ * P₀) * U₀) * Φ Z
  rw [Ψ.map_mul, Ψ.map_mul, mul_assoc, mul_assoc, hCZ, ← hPW, hUndo]

end EValuesFactorization
