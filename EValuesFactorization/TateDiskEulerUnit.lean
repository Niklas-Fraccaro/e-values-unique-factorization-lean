import EValuesFactorization.TateDiskDivision
import EValuesFactorization.TateDiskFromRadius
import EValuesFactorization.TateEulerFallingConnection
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Stage15TwoSidedDeterminantClassification

/-! A logarithmic Euler derivative excludes zeros away from the center. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

private theorem derivative_product (a b : TateDisk K r) :
    derivative (a * b) = derivative a * b + a * derivative b := by
  apply taylor_injective r
  simp only [taylor_derivative, map_mul, map_add, Derivation.leibniz, smul_eq_mul]
  ring

private theorem derivative_ofPolynomial (p : K[X]) :
    derivative (ofPolynomial (r := r) p) = ofPolynomial p.derivative := by
  apply taylor_injective r
  rw [taylor_derivative]
  change PowerSeries.derivative K (taylor r (↑(show GaussPolynomial K r from p))) =
    taylor r (↑(show GaussPolynomial K r from p.derivative))
  rw [taylor_coe, taylor_coe, PowerSeries.derivative_coe]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem isCoprime_poly_X_of_coeff_zero_ne_zero (p : K[X]) (h : p.coeff 0 ≠ 0) :
    IsCoprime p X := by
  refine ⟨C (p.coeff 0)⁻¹, -(C (p.coeff 0)⁻¹ * p.divX), ?_⟩
  have hdiv : p - p.divX * X = C (p.coeff 0) :=
    sub_eq_iff_eq_add.mpr ((divX_mul_X_add p).symm.trans (add_comm _ _))
  calc
    _ = C (p.coeff 0)⁻¹ * (p - p.divX * X) := by ring
    _ = _ := by rw [hdiv, ← map_mul, inv_mul_cancel₀ h, map_one]

/-- In characteristic zero, a disk function with analytic logarithmic Euler
derivative and nonzero constant coefficient is a unit on the whole disk. -/
theorem isUnit_of_euler_eq_mul [CharZero K] {f : TateDisk K r}
    (h₀ : evalAtZero r f ≠ 0) (a : TateDisk K r) (h : euler f = a * f) : IsUnit f := by
  have hf : f ≠ 0 := fun hzero => h₀ (by rw [hzero, map_zero])
  obtain ⟨u, p, hm, hp, hfac⟩ := exists_weierstrass_preparation hf
  have hConst : p.coeff 0 ≠ 0 := by
    intro hzero
    apply h₀
    rw [hfac, map_mul]
    change evalAtZero r (u : TateDisk K r) *
      evalAtZero r (↑(show GaussPolynomial K r from p) : TateDisk K r) = 0
    rw [evalAtZero_coe, hzero, mul_zero]
  let t := ofPolynomial (K := K) (r := r)
  let x := coordinate (K := K) r
  change x * derivative f = a * f at h
  rw [hfac, derivative_product, derivative_ofPolynomial] at h
  have hDiff : (u : TateDisk K r) * (x * t p.derivative) =
      t p * (a * (u : TateDisk K r) - x * derivative (u : TateDisk K r)) := by
    change x * (derivative (u : TateDisk K r) * t p +
      (u : TateDisk K r) * t p.derivative) = a * ((u : TateDisk K r) * t p) at h
    linear_combination h
  have hDvd : t p ∣ t (X * p.derivative) := by
    use (↑u⁻¹ : TateDisk K r) * (a * (u : TateDisk K r) - x * derivative (u : TateDisk K r))
    rw [map_mul]
    change x * t p.derivative = _
    calc
      _ = (↑u⁻¹ : TateDisk K r) * ((u : TateDisk K r) * (x * t p.derivative)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hDiff]; ring
  have hpDiv : p ∣ X * p.derivative := dvd_of_ofPolynomial_dvd_of_distinguished hm hp hDvd
  have hd : p.derivative = 0 := Polynomial.dvd_derivative_iff.mp
    ((isCoprime_poly_X_of_coeff_zero_ne_zero p hConst).dvd_of_dvd_mul_left hpDiv)
  have hConstEq := Polynomial.eq_C_of_derivative_eq_zero hd
  have hc : p.coeff 0 = 1 := by
    have hLead := congrArg Polynomial.leadingCoeff hConstEq
    rw [hm.leadingCoeff, Polynomial.leadingCoeff_C] at hLead
    exact hLead.symm
  have hpOne : p = 1 := hConstEq.trans (by rw [hc, map_one])
  rw [hfac, hpOne, map_one, mul_one]
  exact u.isUnit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A regular-singular reduction is an analytic matrix unit on every closed
disk strictly inside its radius on which the Euler coefficient is analytic. -/
theorem exists_unit_analyticEulerReduction_of_lt_radius [CharZero K]
    (G : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hDet : PowerSeries.constantCoeff K Y.det ≠ 0)
    (hRadius : (r : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y -
      Y * (PowerSeries.C K).mapMatrix M) :
    ∃ A : (Matrix ι ι (TateDisk K r))ˣ,
      (taylor r).mapMatrix (A : Matrix ι ι (TateDisk K r)) = Y ∧
      (A : Matrix ι ι (TateDisk K r)).map euler =
        G * (A : Matrix ι ι (TateDisk K r)) -
          (A : Matrix ι ι (TateDisk K r)) * (algebraMap K (TateDisk K r)).mapMatrix M := by
  choose entries hEntries using fun i j => exists_taylor_eq_of_lt_powerSeriesRadius (Y i j)
    (hRadius.trans_le (matrixPowerSeriesRadius_le_entry Y i j))
  let A : Matrix ι ι (TateDisk K r) := entries
  have hAY : (taylor r).mapMatrix A = Y := Matrix.ext hEntries
  have hDet₀ : evalAtZero r A.det ≠ 0 := by
    rw [← constantCoeff_taylor, RingHom.map_det, hAY]
    exact hDet
  let g := G.trace - algebraMap K (TateDisk K r) M.trace
  have hg : taylor r g = ((taylor r).mapMatrix G).trace -
      ((PowerSeries.C K).mapMatrix M).trace := by
    change taylor r (G.trace - algebraMap K (TateDisk K r) M.trace) = _
    rw [map_sub, taylor_algebraMap]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hEulerDet : powerSeriesEuler Y.det =
      (((taylor r).mapMatrix G).trace - ((PowerSeries.C K).mapMatrix M).trace) * Y.det := by
    apply StrictEUnit.scaled_derivation_det_two_sided (PowerSeries.derivative K) PowerSeries.X
    intro i j
    exact congrArg (fun B : Matrix ι ι K⟦X⟧ => B i j) hY
  have hEq : euler A.det = g * A.det := by
    apply taylor_injective r
    rw [taylor_euler, map_mul, RingHom.map_det, hAY, hg]
    exact hEulerDet
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_of_euler_eq_mul hDet₀ g hEq)
  refine ⟨u, hu ▸ hAY, ?_⟩
  have hδ : (taylor r).mapMatrix (A.map euler) = Y.map powerSeriesEuler := by
    rw [← hAY]
    exact Matrix.ext fun i j => taylor_euler (A i j)
  have hConst : (taylor r).mapMatrix ((algebraMap K (TateDisk K r)).mapMatrix M) =
        (PowerSeries.C K).mapMatrix M := Matrix.ext fun i j => taylor_algebraMap r (M i j)
  rw [hu]
  have hT := hY
  rw [← hδ, ← hAY, ← hConst, ← map_mul, ← map_mul, ← map_sub] at hT
  exact Matrix.ext fun i j => taylor_injective r (congrArg (fun Q : Matrix ι ι K⟦X⟧ => Q i j) hT)

/-- The inverse of a regular-singular reduction converges on every closed disk
strictly inside the reduction's radius on which its Euler coefficient is analytic. -/
theorem exists_matrixInverse_of_lt_radius_of_euler [CharZero K]
    (G : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hDet : PowerSeries.constantCoeff K Y.det ≠ 0)
    (hRadius : (r : ℝ≥0∞) < matrixPowerSeriesRadius Y)
    (hY : Y.map powerSeriesEuler = (taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M) :
    ∃ Z : Matrix ι ι K⟦X⟧, Y * Z = 1 ∧ Z * Y = 1 ∧
      (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Z := by
  obtain ⟨u, hAY, _⟩ := exists_unit_analyticEulerReduction_of_lt_radius G Y M hDet hRadius hY
  let B : Matrix ι ι (TateDisk K r) := ↑u⁻¹
  let Z := (taylor r).mapMatrix B
  have hab : (u : Matrix ι ι (TateDisk K r)) * B = 1 := u.mul_inv
  have hba : B * (u : Matrix ι ι (TateDisk K r)) = 1 := u.inv_mul
  refine ⟨Z, ?_, ?_, ?_⟩
  · rw [← hAY, show Z = (taylor r).mapMatrix B from rfl, ← map_mul, hab, map_one]
  · rw [← hAY, show Z = (taylor r).mapMatrix B from rfl, ← map_mul, hba, map_one]
  · refine le_iInf fun i => le_iInf fun j => ?_
    let F := FormalMultilinearSeries.ofScalars K (fun n => PowerSeries.coeff K n (Z i j))
    apply F.le_radius_of_bound ‖B i j‖
    intro n
    simp only [F, FormalMultilinearSeries.ofScalars_norm]
    exact weighted_taylor_coeff_le r (B i j) n

/-- The formal inverse has at least the common radius of the coefficient and
the regular-singular reduction, even if neither converges on the boundary. -/
theorem exists_matrixInverse_radius_ge_of_euler [CharZero K]
    (G Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hDet : PowerSeries.constantCoeff K Y.det ≠ 0)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M) :
    ∃ Z : Matrix ι ι K⟦X⟧, Y * Z = 1 ∧ Z * Y = 1 ∧
      min (matrixPowerSeriesRadius G) (matrixPowerSeriesRadius Y) ≤ matrixPowerSeriesRadius Z := by
  have hUnit : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hDet))
  obtain ⟨u, hu⟩ := hUnit
  let Z : Matrix ι ι K⟦X⟧ := ↑u⁻¹
  have hYZ : Y * Z = 1 := by rw [← hu]; exact u.mul_inv
  have hZY : Z * Y = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨Z, hYZ, hZY, ENNReal.le_of_forall_nnreal_lt fun s hs => ?_⟩
  by_cases hs₀ : s = 0
  · simp [hs₀]
  haveI : Fact (0 < s) := ⟨pos_iff_ne_zero.mpr hs₀⟩
  obtain ⟨hG, hRadY⟩ := lt_min_iff.mp hs
  choose entries hEntries using fun i j => exists_taylor_eq_of_lt_powerSeriesRadius (G i j)
    (hG.trans_le (matrixPowerSeriesRadius_le_entry G i j))
  let A : Matrix ι ι (TateDisk K s) := entries
  have hA : (taylor s).mapMatrix A = G := Matrix.ext hEntries
  obtain ⟨W, hYW, _, hRadW⟩ := exists_matrixInverse_of_lt_radius_of_euler A Y M hDet
    hRadY (by rwa [hA])
  have hWZ : W = Z := by
    calc
      W = (Z * Y) * W := by rw [hZY, one_mul]
      _ = Z := by rw [mul_assoc, hYW, mul_one]
  rwa [hWZ] at hRadW

end EValuesFactorization.TateDisk
