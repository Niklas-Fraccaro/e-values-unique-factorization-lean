import EValuesFactorization.TateLaurentPolynomialEval
import EValuesFactorization.TateLaurentPowerSeriesIntersection
import EValuesFactorization.ClearedLaurentEulerNormalization

/-! The finite Laurent frame change makes the regular-singular coefficient analytic. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped NNReal LaurentSeries PowerSeries

namespace EValuesFactorization.TateDisk

variable {K A ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)] [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 2300000 in
/-- An invertible formal Laurent Euler frame with constant right residue
admits a finite Laurent analytic gauge to a normalized power-series frame.
Its transformed coefficient is analytic on the whole disk and the residue
is the same constant matrix. -/
theorem exists_normalized_analyticEuler_of_laurent
    (G : Matrix ι ι A) (Y : (Matrix ι ι K⸨X⸩)ˣ) (M : Matrix ι ι K)
    (hY : (Y : Matrix ι ι K⸨X⸩).map laurentEuler =
      (laurentTaylor (K := K) r A).mapMatrix G * (Y : Matrix ι ι K⸨X⸩) -
        (Y : Matrix ι ι K⸨X⸩) * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) :
    ∃ (U : (Matrix ι ι (LaurentPolynomial K))ˣ) (G₀ : Matrix ι ι (TateDisk K r))
      (Z : Matrix ι ι K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      (Y : Matrix ι ι K⸨X⸩) =
        laurentPolynomialToSeries.toRingHom.mapMatrix (U : Matrix ι ι (LaurentPolynomial K)) *
          (ofPowerSeries ℤ K).mapMatrix Z ∧
      Z.map powerSeriesEuler = (taylor r).mapMatrix G₀ * Z - Z * (PowerSeries.C K).mapMatrix M ∧
      let f := laurentPolynomialEval (L := K) r A
      let P := f.mapMatrix (U : Matrix ι ι (LaurentPolynomial K))
      f.mapMatrix ((U : Matrix ι ι (LaurentPolynomial K)).map finiteLaurentEuler) +
        P * (algebraMap (TateDisk K r) A).mapMatrix G₀ = G * P := by
  let e : A →+* K⸨X⸩ := laurentTaylor r A
  let f : LaurentPolynomial K →+* A := laurentPolynomialEval r A
  let E : Matrix ι ι A →+* Matrix ι ι K⸨X⸩ := e.mapMatrix
  let Φ : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K⸨X⸩ := (ofPowerSeries ℤ K).mapMatrix
  let Ψ : Matrix ι ι (LaurentPolynomial K) →+* Matrix ι ι K⸨X⸩ :=
    laurentPolynomialToSeries.toRingHom.mapMatrix
  let I : Matrix ι ι (TateDisk K r) →+* Matrix ι ι A := (algebraMap (TateDisk K r) A).mapMatrix
  let T : Matrix ι ι (TateDisk K r) →+* Matrix ι ι K⟦X⟧ := (taylor r).mapMatrix
  obtain ⟨U, Z, hZ₀, hFactor⟩ := exists_normalized_powerSeries_of_laurentMatrix Y
  let U₀ : Matrix ι ι (LaurentPolynomial K) := U
  let P := f.mapMatrix U₀
  let Q := f.mapMatrix (↑U⁻¹ : Matrix ι ι (LaurentPolynomial K))
  let D := f.mapMatrix (U₀.map finiteLaurentEuler)
  let G₁ := Q * (G * P - D)
  let Zₗ := Φ Z
  let Pₗ := E P
  let C₀ := (PowerSeries.C K).mapMatrix M
  let Cₗ := (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M
  have hPunit : IsUnit P := U.isUnit.map f.mapMatrix
  have hPQ : P * Q = 1 := by
    change f.mapMatrix U₀ * f.mapMatrix (↑U⁻¹ : Matrix ι ι (LaurentPolynomial K)) = 1
    rw [← map_mul f.mapMatrix, show U₀ * (↑U⁻¹ : Matrix ι ι (LaurentPolynomial K)) = 1 from U.mul_inv, map_one]
  have hG₁ : D + P * G₁ = G * P := by
    change D + P * (Q * (G * P - D)) = G * P
    rw [← mul_assoc, hPQ, one_mul, ← add_sub_assoc, add_sub_cancel_left]
  have hEval (V : Matrix ι ι (LaurentPolynomial K)) : E (f.mapMatrix V) = Ψ V :=
    Matrix.ext fun i j => RingHom.congr_fun (laurentTaylor_comp_laurentPolynomialEval (L := K) (A := A) (r := r)) (V i j)
  have hDerivP : E D = Pₗ.map laurentEuler := by
    change E (f.mapMatrix (U₀.map finiteLaurentEuler)) = (E (f.mapMatrix U₀)).map laurentEuler
    rw [hEval, hEval]
    exact Matrix.ext fun i j => laurentPolynomialToSeries_finiteLaurentEuler (U₀ i j)
  have hDerivZ : Φ (Z.map powerSeriesEuler) = Zₗ.map laurentEuler :=
    Matrix.ext fun i j => ofPowerSeries_powerSeriesEuler (Z i j)
  have hC : Φ C₀ = Cₗ := Matrix.ext fun i j => ofPowerSeries_C (M i j)
  have hFactor' : (Y : Matrix ι ι K⸨X⸩) = Pₗ * Zₗ := by
    change (Y : Matrix ι ι K⸨X⸩) = E (f.mapMatrix U₀) * Φ Z
    rw [hEval]
    exact hFactor
  have hTransport : E D + Pₗ * E G₁ = E G * Pₗ := by
    change E D + E P * E G₁ = E G * E P
    rw [← E.map_mul, ← E.map_mul, ← E.map_add, hG₁]
  have hMul : (Pₗ * Zₗ).map laurentEuler = Pₗ.map laurentEuler * Zₗ + Pₗ * Zₗ.map laurentEuler :=
    euler_map_mul_laurent Pₗ Zₗ
  have hZₗ : Zₗ.map laurentEuler = E G₁ * Zₗ - Zₗ * Cₗ := by
    change (Y : Matrix ι ι K⸨X⸩).map laurentEuler =
      E G * (Y : Matrix ι ι K⸨X⸩) - (Y : Matrix ι ι K⸨X⸩) * Cₗ at hY
    rw [hFactor', hMul, ← hDerivP, ← mul_assoc (E G), ← hTransport] at hY
    apply (hPunit.map E).mul_left_cancel
    change Pₗ * Zₗ.map laurentEuler = Pₗ * (E G₁ * Zₗ - Zₗ * Cₗ)
    calc
      _ = (E D * Zₗ + Pₗ * Zₗ.map laurentEuler) - E D * Zₗ := by noncomm_ring
      _ = _ := by rw [hY]; noncomm_ring
  have hUnitZ : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [RingHom.map_det, hZ₀, Matrix.det_one]; exact isUnit_one))
  obtain ⟨V, hV⟩ := hUnitZ
  let Zi : Matrix ι ι K⟦X⟧ := ↑V⁻¹
  have hZZi : Z * Zi = 1 := hV ▸ V.mul_inv
  have hZiZ : Zi * Z = 1 := hV ▸ V.inv_mul
  let F := (Z.map powerSeriesEuler + Z * C₀) * Zi
  have hF : Φ F = E G₁ := by
    change Φ ((Z.map powerSeriesEuler + Z * C₀) * Zi) = E G₁
    rw [Φ.map_mul, Φ.map_add, Φ.map_mul, hDerivZ, hC, hZₗ]
    change (E G₁ * Zₗ - Zₗ * Cₗ + Zₗ * Cₗ) * Φ Zi = E G₁
    rw [sub_add_cancel, mul_assoc]
    change E G₁ * (Φ Z * Φ Zi) = E G₁
    rw [← Φ.map_mul, hZZi, Φ.map_one, mul_one]
  have hExists (i j : ι) : ∃ a : TateDisk K r, algebraMap (TateDisk K r) A a = G₁ i j ∧
      taylor r a = F i j :=
    exists_tate_of_laurentTaylor_isPowerSeries (G₁ i j) (F i j)
      (congrArg (fun V : Matrix ι ι K⸨X⸩ => V i j) hF.symm)
  choose g hIg hTg using hExists
  let G₀ : Matrix ι ι (TateDisk K r) := g
  have hIG : I G₀ = G₁ := Matrix.ext hIg
  have hTG : T G₀ = F := Matrix.ext hTg
  refine ⟨U, G₀, Z, hZ₀, hFactor, ?_, ?_⟩
  · change Z.map powerSeriesEuler = T G₀ * Z - Z * C₀
    rw [hTG]
    change Z.map powerSeriesEuler = ((Z.map powerSeriesEuler + Z * C₀) * Zi) * Z - Z * C₀
    rw [mul_assoc, hZiZ, mul_one, add_sub_cancel_right]
  · change D + P * I G₀ = G * P
    rw [hIG]
    exact hG₁

end EValuesFactorization.TateDisk
