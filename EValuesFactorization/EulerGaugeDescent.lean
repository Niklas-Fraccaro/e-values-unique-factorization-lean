import EValuesFactorization.EulerPowerDescent
import EValuesFactorization.TateEulerFallingConnection

/-! A normalized analytic gauge with a supported solution descends meromorphically. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries NNReal

namespace EValuesFactorization

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]

/-- The transformed connection has an analytic numerator and the gauge
determinant as denominator. Both can be contracted to the descended disk. -/
theorem exists_meromorphicEulerGauge_descent (hm : 0 < m)
    (G H : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hH₀ : (TateDisk.evalAtZero r).mapMatrix H = 1)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M)
    (hZ : ∀ i j n, ¬ m ∣ n →
      PowerSeries.coeff K n (((TateDisk.taylor r).mapMatrix H * Y) i j) = 0) :
    let a := (H.map TateDisk.euler + H * G) * H.adjugate
    let b := H.det
    let Z' := ((TateDisk.taylor r).mapMatrix H * Y).map (downsamplePowerSeries m)
    ∃ D' : Matrix ι ι K⟦X⟧,
      D' * Z' = (m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
      TateDisk.evalAtZero (r ^ m) (TateDisk.downsample b) ≠ 0 ∧
      ∀ i j, TateDisk.taylor (r ^ m) (TateDisk.downsample (a i j)) =
        TateDisk.taylor (r ^ m) (TateDisk.downsample b) * D' i j := by
  let t := TateDisk.taylor (K := K) r
  let H₀ := t.mapMatrix H
  let G₀ := t.mapMatrix G
  let a := (H.map TateDisk.euler + H * G) * H.adjugate
  let Z := H₀ * Y
  let c := PowerSeries.constantCoeff K
  have hH : c.mapMatrix H₀ = 1 := by
    apply Matrix.ext
    intro i j
    exact (TateDisk.constantCoeff_taylor r (H i j)).trans
      (congrArg (fun A : Matrix ι ι K => A i j) hH₀)
  have hHb : TateDisk.evalAtZero r H.det ≠ 0 := by
    rw [RingHom.map_det, hH₀, Matrix.det_one]
    exact one_ne_zero
  have hunit : IsUnit H₀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det, hH, Matrix.det_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  let D := (H₀.map powerSeriesEuler + H₀ * G₀) * (↑u⁻¹ : Matrix ι ι K⟦X⟧)
  have hDH : D * H₀ = H₀.map powerSeriesEuler + H₀ * G₀ := by
    calc
      D * H₀ = D * ↑u := congrArg (fun A => D * A) hu.symm
      _ = _ := by dsimp only [D]; rw [mul_assoc, Units.inv_mul, mul_one]
  have hδ : t.mapMatrix (H.map TateDisk.euler) = H₀.map powerSeriesEuler :=
    Matrix.ext fun i j => TateDisk.taylor_euler (H i j)
  have hn : t.mapMatrix a = t H.det • D := by
    change t.mapMatrix ((H.map TateDisk.euler + H * G) * H.adjugate) = _
    rw [map_mul, map_add, map_mul, hδ, RingHom.map_adjugate]
    change (H₀.map powerSeriesEuler + H₀ * G₀) * H₀.adjugate = _
    rw [← hDH, mul_assoc, Matrix.mul_adjugate, mul_smul_comm, mul_one, RingHom.map_det]
  have ha (i j : ι) : t (a i j) = t H.det * D i j :=
    congrArg (fun A : Matrix ι ι K⟦X⟧ => A i j) hn
  have hZ₀ : c.mapMatrix Z = 1 := by
    change c.mapMatrix (H₀ * Y) = _
    rw [map_mul, hH, hY₀, mul_one]
  have hEq : D * Z = Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M := by
    change D * (H₀ * Y) = (H₀ * Y).map powerSeriesEuler +
      (H₀ * Y) * (PowerSeries.C K).mapMatrix M
    rw [← mul_assoc D H₀ Y, hDH, powerSeriesEuler_matrix_mul, hY]
    change (H₀.map powerSeriesEuler + H₀ * G₀) * Y = _
    noncomm_ring
  obtain ⟨D', hEquation, hDenom, hDescended⟩ :=
    exists_meromorphicEulerConnection_descent hm a H.det Z D M hHb ha hZ₀ hZ hEq
  exact ⟨D', hEquation, hDenom, fun i j => (hDescended i j).2⟩

end EValuesFactorization
