import EValuesFactorization.EulerPowerDescent
import EValuesFactorization.PowerSeriesDownsamplingRadius
import EValuesFactorization.TateEulerFallingConnection

/-! An invertible analytic gauge gives an analytic connection after descent. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries NNReal ENNReal LaurentSeries

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]

/-- If the supported reduction is obtained by a normalized analytic unit
gauge, the descended connection coefficients belong to the smaller Tate disk. -/
theorem exists_analyticEulerGauge_descent_with_pullback (hm : 0 < m)
    (G : Matrix ι ι (TateDisk K r)) (H : (Matrix ι ι (TateDisk K r))ˣ)
    (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hH₀ : (TateDisk.evalAtZero r).mapMatrix (H : Matrix ι ι (TateDisk K r)) = 1)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n
      (((TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) i j) = 0) :
    let Z := (TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y
    let Z' := Z.map (downsamplePowerSeries m)
    ∃ D' : Matrix ι ι (TateDisk K (r ^ m)),
      (TateDisk.taylor (r ^ m)).mapMatrix D' * Z' =
        (m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
      (∀ i j, powerSeriesRadius (Z' i j) = powerSeriesRadius (Z i j) ^ m) ∧
      ((TateDisk.expand K r m hm).mapMatrix D') * (H : Matrix ι ι (TateDisk K r)) =
        (H : Matrix ι ι (TateDisk K r)).map TateDisk.euler + (H : Matrix ι ι (TateDisk K r)) * G := by
  let t := TateDisk.taylor (K := K) r
  let A : Matrix ι ι (TateDisk K r) := ↑H
  let U : Matrix ι ι (TateDisk K r) := ↑H⁻¹
  let D := (A.map TateDisk.euler + A * G) * U
  let Z := t.mapMatrix A * Y
  let Z' := Z.map (downsamplePowerSeries m)
  have hDZ : D * A = A.map TateDisk.euler + A * G := by
    change (A.map TateDisk.euler + A * G) * U * A = _
    rw [mul_assoc, show U * A = 1 from H.inv_mul, mul_one]
  have hδ : t.mapMatrix (A.map TateDisk.euler) = (t.mapMatrix A).map powerSeriesEuler :=
    Matrix.ext fun i j => TateDisk.taylor_euler (A i j)
  have hEq : t.mapMatrix D * Z = Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M := by
    have hMapped : t.mapMatrix D * t.mapMatrix A =
        (t.mapMatrix A).map powerSeriesEuler + t.mapMatrix A * t.mapMatrix G := by
      calc
        _ = t.mapMatrix (D * A) := (t.mapMatrix.map_mul D A).symm
        _ = _ := by rw [hDZ, map_add, hδ, map_mul]
    change t.mapMatrix D * (t.mapMatrix A * Y) =
      (t.mapMatrix A * Y).map powerSeriesEuler + (t.mapMatrix A * Y) * (PowerSeries.C K).mapMatrix M
    rw [← mul_assoc, hMapped, powerSeriesEuler_matrix_mul, hY]
    noncomm_ring
  have hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1 := by
    have hA₀ : (PowerSeries.constantCoeff K).mapMatrix (t.mapMatrix A) = (TateDisk.evalAtZero r).mapMatrix A :=
      Matrix.ext fun i j => TateDisk.constantCoeff_taylor r (A i j)
    change (PowerSeries.constantCoeff K).mapMatrix (t.mapMatrix A * Y) = 1
    rw [map_mul, hA₀, hH₀, hY₀, mul_one]
  obtain ⟨P, hP, _, hFraction⟩ := exists_meromorphicEulerConnection_descent hm D 1
    Z (t.mapMatrix D) M (by rw [map_one]; exact one_ne_zero)
    (fun i j => by rw [map_one, one_mul]; rfl) hZ₀ hZ hEq
  have hOne : TateDisk.taylor (r ^ m) (TateDisk.downsample (1 : TateDisk K r)) = 1 := by
    rw [TateDisk.taylor_downsample hm, map_one]
    apply PowerSeries.ext
    intro n
    rw [coeff_downsamplePowerSeries, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, mul_ne_zero hm.ne' hn]
  let D' : Matrix ι ι (TateDisk K (r ^ m)) := D.map TateDisk.downsample
  have hD' : (TateDisk.taylor (r ^ m)).mapMatrix D' = P := by
    apply Matrix.ext
    intro i j
    exact ((hFraction i j).2).trans (by rw [hOne, one_mul])
  refine ⟨D', ?_, (fun i j => ?_), ?_⟩
  · rw [hD']
    exact hP
  · exact powerSeriesRadius_downsample_of_support hm (Z i j) (hZ i j)
  · have hExpand : (TateDisk.expand K r m hm).mapMatrix D' = D := by
      ext i j : 1
      change TateDisk.expand K r m hm (D' i j) = D i j
      apply TateDisk.powerToLaurentTaylor_injective r
      rw [TateDisk.powerToLaurentTaylor_expand]
      have h := congrArg (fun Q : Matrix ι ι K⟦X⟧ => Q i j) hD'
      change TateDisk.taylor (r ^ m) (D' i j) = P i j at h
      change TateDisk.formalLaurentExpand K m hm
        ((TateDisk.taylor (r ^ m) (D' i j) : K⟦X⟧) : K⸨X⸩) = (t (D i j) : K⸨X⸩)
      rw [h]
      exact (hFraction i j).1
    rw [hExpand]
    exact hDZ

/-- The analytic Frobenius descendant satisfies the formal Euler equation
and downsampling raises each supported entry radius to the cover degree. -/
theorem exists_analyticEulerGauge_descent (hm : 0 < m)
    (G : Matrix ι ι (TateDisk K r)) (H : (Matrix ι ι (TateDisk K r))ˣ)
    (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hH₀ : (TateDisk.evalAtZero r).mapMatrix (H : Matrix ι ι (TateDisk K r)) = 1)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n
      (((TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) i j) = 0) :
    let Z := (TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y
    let Z' := Z.map (downsamplePowerSeries m)
    ∃ D' : Matrix ι ι (TateDisk K (r ^ m)),
      (TateDisk.taylor (r ^ m)).mapMatrix D' * Z' =
        (m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
      ∀ i j, powerSeriesRadius (Z' i j) = powerSeriesRadius (Z i j) ^ m := by
  obtain ⟨D', hEquation, hRadius, _⟩ :=
    exists_analyticEulerGauge_descent_with_pullback hm G H Y M hH₀ hY₀ hY hZ
  exact ⟨D', hEquation, hRadius⟩

/-- The Taylor matrix of an analytic matrix on the disk has radius at least
the radius of the disk. -/
theorem le_matrixPowerSeriesRadius_taylorMapMatrix
    (A : Matrix ι ι (TateDisk K r)) :
    (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius ((TateDisk.taylor r).mapMatrix A) := by
  refine le_iInf fun i => le_iInf fun j => ?_
  let F := FormalMultilinearSeries.ofScalars K
    (fun n => PowerSeries.coeff K n (TateDisk.taylor r (A i j)))
  apply F.le_radius_of_bound ‖A i j‖
  intro n
  rw [show ‖F n‖ = ‖PowerSeries.coeff K n (TateDisk.taylor r (A i j))‖ from
    FormalMultilinearSeries.ofScalars_norm _ _ _]
  exact TateDisk.weighted_taylor_coeff_le r (A i j) n

/-- An analytic matrix unit preserves the ordinary radius up to the disk radius. -/
theorem truncate_matrixPowerSeriesRadius_eq_of_analyticGauge
    (H : (Matrix ι ι (TateDisk K r))ˣ) (Y : Matrix ι ι K⟦X⟧) :
    min (r : ℝ≥0∞) (matrixPowerSeriesRadius
      ((TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y)) =
      min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y) := by
  let t : Matrix ι ι (TateDisk K r) →+* Matrix ι ι K⟦X⟧ := (TateDisk.taylor r).mapMatrix
  let P := Units.map t.toMonoidHom H
  have hP : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (P : Matrix ι ι K⟦X⟧) :=
    le_matrixPowerSeriesRadius_taylorMapMatrix (H : Matrix ι ι (TateDisk K r))
  have hPi : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (↑P⁻¹ : Matrix ι ι K⟦X⟧) :=
    le_matrixPowerSeriesRadius_taylorMapMatrix (↑H⁻¹ : Matrix ι ι (TateDisk K r))
  have hOne : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (1 : Matrix ι ι K⟦X⟧) := by
    rw [← map_one t]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix (1 : Matrix ι ι (TateDisk K r))
  simpa only [Units.val_one, mul_one] using
    truncate_matrixPowerSeriesRadius_eq_of_gauge (r : ℝ≥0∞) P 1 Y hP hPi hOne (by simpa using hOne)

omit [IsUltrametricDist K] [CompleteSpace K] [DecidableEq ι] in
/-- On a supported matrix, downsampling raises the ordinary radius to the
power of the cover degree. -/
theorem matrixPowerSeriesRadius_downsample_of_support (hm : 0 < m)
    (Z : Matrix ι ι K⟦X⟧)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n (Z i j) = 0) :
    matrixPowerSeriesRadius (Z.map (downsamplePowerSeries m)) = matrixPowerSeriesRadius Z ^ m := by
  have hEntry (i j : ι) : powerSeriesRadius ((Z.map (downsamplePowerSeries m)) i j) =
      powerSeriesRadius (Z i j) ^ m := powerSeriesRadius_downsample_of_support hm (Z i j) (hZ i j)
  apply le_antisymm
  · cases isEmpty_or_nonempty ι with
    | inl h =>
      letI : IsEmpty ι := h
      simp [matrixPowerSeriesRadius, iInf_of_empty, ENNReal.top_pow hm.ne']
    | inr h =>
      let a (ij : ι × ι) := powerSeriesRadius (Z ij.1 ij.2)
      obtain ⟨ij, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (ι × ι)) a Finset.univ_nonempty
      have hR : matrixPowerSeriesRadius Z = a ij := by
        apply le_antisymm (matrixPowerSeriesRadius_le_entry _ _ _)
        exact le_iInf fun i => le_iInf fun j => hMin (i, j) (Finset.mem_univ _)
      exact (matrixPowerSeriesRadius_le_entry _ ij.1 ij.2).trans_eq ((hEntry _ _).trans (by rw [hR]))
  · refine le_iInf fun i => le_iInf fun j => ?_
    rw [hEntry]
    exact pow_le_pow_left' (matrixPowerSeriesRadius_le_entry Z i j) m

omit [Fact (0 < r ^ m)] in
/-- The power map raises the truncated ordinary radius of the ungauged
reduction to the cover degree when an analytic unit gauge gives support. -/
theorem truncate_matrixPowerSeriesRadius_downsample_eq_of_analyticGauge
    (hm : 0 < m) (H : (Matrix ι ι (TateDisk K r))ˣ) (Y : Matrix ι ι K⟦X⟧)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n
      (((TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) i j) = 0) :
    let Z := (TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y
    min ((r ^ m : ℝ≥0) : ℝ≥0∞) (matrixPowerSeriesRadius (Z.map (downsamplePowerSeries m))) =
      (min (r : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ m := by
  let Z := (TateDisk.taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y
  change min ((r ^ m : ℝ≥0) : ℝ≥0∞) (matrixPowerSeriesRadius (Z.map (downsamplePowerSeries m))) = _
  rw [matrixPowerSeriesRadius_downsample_of_support hm Z hZ, ENNReal.coe_pow,
    ← truncate_matrixPowerSeriesRadius_eq_of_analyticGauge H Y]
  change min ((r : ℝ≥0∞) ^ m) ((matrixPowerSeriesRadius Z) ^ m) =
    (min (r : ℝ≥0∞) (matrixPowerSeriesRadius Z)) ^ m
  rcases le_total (r : ℝ≥0∞) (matrixPowerSeriesRadius Z) with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left' h m)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left' h m)]

end EValuesFactorization
