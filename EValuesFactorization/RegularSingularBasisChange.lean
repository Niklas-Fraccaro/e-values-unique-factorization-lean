import EValuesFactorization.TateEulerGaugeRestriction

/-! Simultaneous constant conjugation of the regular-singular connection and residue. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

universe u v

variable {K : Type u} {E : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {r : ℝ≥0} [Fact (0 < r)] {d : ℕ}

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem powerSeriesEuler_constantMatrix (A : Matrix (Fin d) (Fin d) K) :
    ((PowerSeries.C K).mapMatrix A).map powerSeriesEuler = 0 := by
  ext i j : 1
  simp [powerSeriesEuler, RingHom.mapMatrix_apply, Matrix.map_apply]

private theorem euler_algebraMapMatrix (A : Matrix (Fin d) (Fin d) K) :
    ((algebraMap K (TateDisk K r)).mapMatrix A).map euler = 0 := by
  let T := taylor (K := K) r
  apply Matrix.map_injective (taylor_injective r)
  have h (i j : Fin d) : T (euler (algebraMap K (TateDisk K r) (A i j))) = 0 := by
    rw [taylor_euler, taylor_algebraMap]
    simp [powerSeriesEuler]
  ext i j : 1
  change T (euler (algebraMap K (TateDisk K r) (A i j))) = T 0
  rw [h, map_zero]

set_option maxHeartbeats 1300000 in
/-- A fixed constant conjugation preserves the capped Gauss radius on every
smaller concentric disk as well as the capped ordinary radius. -/
theorem exists_regularSingular_conjugation_preserves_radii_on_disks
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (U : (Matrix (Fin d) (Fin d) K)ˣ)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    let M' := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (U : Matrix (Fin d) (Fin d) K)
    ∃ (G' : Matrix (Fin d) (Fin d) (TateDisk K r)) (W : Matrix (Fin d) (Fin d) K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      W.map powerSeriesEuler = (taylor r).mapMatrix G' * W - W * (PowerSeries.C K).mapMatrix M' ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius W) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) ∧
      ∀ {s : ℝ≥0} [Fact (0 < s)] (hs : s ≤ r) {L : Type v}
        [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [Algebra K L] [CharZero L]
        {t : L} (ht : IsGaussPoint (K := K) s t),
        let σ := restrict (K := K) hs
        min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix G'))) =
          min (s : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht (σ.mapMatrix G))) := by
  let c := algebraMap K (TateDisk K r)
  let P := Units.map c.mapMatrix.toMonoidHom U
  let D : Matrix (Fin d) (Fin d) (TateDisk K r) := P
  let I : Matrix (Fin d) (Fin d) (TateDisk K r) := ↑P⁻¹
  let T := taylor (K := K) r
  let A := Units.map T.mapMatrix.toMonoidHom P
  let F : Matrix (Fin d) (Fin d) K⟦X⟧ := A
  let F' : Matrix (Fin d) (Fin d) K⟦X⟧ := ↑A⁻¹
  let C : Matrix (Fin d) (Fin d) K →+* Matrix (Fin d) (Fin d) K⟦X⟧ := (PowerSeries.C K).mapMatrix
  let G' := I * G * D
  let W := F' * Y * F
  have hF : F = C (U : Matrix (Fin d) (Fin d) K) :=
    Matrix.ext fun i j => taylor_algebraMap r ((U : Matrix (Fin d) (Fin d) K) i j)
  have hF' : F' = C (↑U⁻¹ : Matrix (Fin d) (Fin d) K) :=
    Matrix.ext fun i j => taylor_algebraMap r ((↑U⁻¹ : Matrix (Fin d) (Fin d) K) i j)
  have hF₀ (N : Matrix (Fin d) (Fin d) K) : (PowerSeries.constantCoeff K).mapMatrix (C N) = N :=
    Matrix.ext fun i j => PowerSeries.constantCoeff_C (N i j)
  have hFprod : F * F' = 1 := A.mul_inv
  have hW₀ : (PowerSeries.constantCoeff K).mapMatrix W = 1 := by
    change (PowerSeries.constantCoeff K).mapMatrix (F' * Y * F) = 1
    rw [map_mul, map_mul, hY₀, mul_one, hF', hF, hF₀, hF₀, U.inv_mul]
  have hG' : T.mapMatrix G' = F' * T.mapMatrix G * F := by
    change T.mapMatrix (I * G * D) = _
    rw [map_mul, map_mul]
    rfl
  have hM' : C ((↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (U : Matrix (Fin d) (Fin d) K)) =
      F' * C M * F := by
    rw [map_mul, map_mul, hF, hF']
  have hW : W.map powerSeriesEuler = T.mapMatrix G' * W -
      W * C ((↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (U : Matrix (Fin d) (Fin d) K)) := by
    change (F' * Y * F).map powerSeriesEuler = _
    have hE : F.map powerSeriesEuler = 0 := by
      rw [hF]
      exact powerSeriesEuler_constantMatrix _
    have hE' : F'.map powerSeriesEuler = 0 := by
      rw [hF']
      exact powerSeriesEuler_constantMatrix _
    rw [powerSeriesEuler_matrix_mul, powerSeriesEuler_matrix_mul, hE, hE', hY, zero_mul,
      zero_add, mul_zero, add_zero, hG', hM']
    change F' * (T.mapMatrix G * Y - Y * C M) * F =
      (F' * T.mapMatrix G * F) * (F' * Y * F) - (F' * Y * F) * (F' * C M * F)
    have hMul (A B : Matrix (Fin d) (Fin d) K⟦X⟧) :
        (F' * A * F) * (F' * B * F) = F' * (A * B) * F := by
      calc
        _ = F' * (A * (F * F') * B) * F := by simp only [mul_assoc]
        _ = _ := by rw [hFprod, mul_one]
    rw [hMul, hMul, mul_sub, sub_mul]
  have hGauge : I.map euler + I * G = G' * I := by
    have hZero : I.map euler = 0 := euler_algebraMapMatrix (↑U⁻¹ : Matrix (Fin d) (Fin d) K)
    rw [hZero, zero_add]
    change I * G = (I * G * D) * I
    rw [mul_assoc, show D * I = 1 from P.mul_inv, mul_one]
  refine ⟨G', W, hW₀, hW, ?_, ?_⟩
  · have hD : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius F := le_matrixPowerSeriesRadius_taylorMapMatrix D
    have hI : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius F' := le_matrixPowerSeriesRadius_taylorMapMatrix I
    exact truncate_matrixPowerSeriesRadius_eq_of_gauge (r : ℝ≥0∞) A⁻¹ A Y hI (by simpa using hD) hD hI
  · intro s hPos hs L hField hUltra hComplete hAlgebra hCharZero t ht
    exact capped_gaussEulerRadius_eq_of_analytic_gauge_restrict hs ht G G' P⁻¹ hGauge

set_option maxHeartbeats 900000 in
/-- Simultaneous constant conjugation of an Euler equation preserves its
normalization and both capped radii. -/
theorem exists_regularSingular_conjugation_preserves_radii {t : E} (ht : IsGaussPoint (K := K) r t)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) (Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (M : Matrix (Fin d) (Fin d) K) (U : (Matrix (Fin d) (Fin d) K)ˣ)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1) :
    let M' := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (U : Matrix (Fin d) (Fin d) K)
    ∃ (G' : Matrix (Fin d) (Fin d) (TateDisk K r)) (W : Matrix (Fin d) (Fin d) K⟦X⟧),
      (PowerSeries.constantCoeff K).mapMatrix W = 1 ∧
      W.map powerSeriesEuler = (taylor r).mapMatrix G' * W - W * (PowerSeries.C K).mapMatrix M' ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius W) = min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) ∧
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G')) =
        min (r : ℝ≥0∞) (matrixPowerSeriesRadius (gaussPointEulerFundamentalMatrix ht G)) := by
  obtain ⟨G', W, hW₀, hW, hOrd, hGen⟩ :=
    exists_regularSingular_conjugation_preserves_radii_on_disks.{u, v} G Y M U hY hY₀
  refine ⟨G', W, hW₀, hW, hOrd, ?_⟩
  simpa only [restrict_self_eq, RingHom.mapMatrix_id, RingHom.id_apply] using hGen (le_refl r) ht

end EValuesFactorization.TateDisk
