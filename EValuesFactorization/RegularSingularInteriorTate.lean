import EValuesFactorization.TateDiskDivision
import EValuesFactorization.ChristolGaussFrobenius
import EValuesFactorization.GenericRationalGauge
import EValuesFactorization.TateDiskEulerUnit
import Mathlib.Analysis.SpecificLimits.Normed

/-! A rational regular-singular connection with good denominator is analytic on every smaller disk. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {r : ℝ≥0} [Fact (0 < r)]

/-- A polynomial with integral coefficients and unit constant term is a
unit on every closed disk strictly smaller than the unit disk. -/
theorem isUnit_ofPolynomial_of_unit_constant (hr : r < 1) (T : K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1) :
    IsUnit (ofPolynomial (r := r) T) := by
  let a := T.coeff 0
  let f : K[X] →ₐ[K] TateDisk K r := ofPolynomial
  let Q := Polynomial.C a - T
  have hQ : gaussNNNorm r Q ≤ r := by
    apply Finset.sup_le
    intro n _
    change ‖(Polynomial.C a - T).coeff n‖₊ * r ^ n ≤ r
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_succ, zero_sub, nnnorm_neg, pow_succ]
      exact (mul_le_mul' (hT (n + 1)) (mul_le_of_le_one_left (zero_le _) (pow_le_one₀ (zero_le _) hr.le))).trans_eq
        (one_mul _)
  let b := algebraMap K (TateDisk K r) a⁻¹
  have hNormB : ‖b‖ = 1 := by
    change ‖algebraMap K (TateDisk K r) a⁻¹‖ = 1
    rw [norm_algebraMap', norm_inv]
    have h : ‖a‖ = 1 := congrArg NNReal.toReal hT₀
    rw [h, inv_one]
  have hSmall : ‖b * f Q‖ < 1 := by
    rw [TateDisk.norm_mul, hNormB, one_mul]
    change (‖ofPolynomial (r := r) Q‖₊ : ℝ) < 1
    rw [nnnorm_ofPolynomial]
    exact_mod_cast hQ.trans_lt hr
  have ha : a ≠ 0 := by
    intro h
    have h' : ‖a‖₊ = 1 := hT₀
    simp [h] at h'
  have hProd : b * f T = 1 - b * f Q := by
    have hOne : b * f (Polynomial.C a) = 1 := by
      rw [show f (Polynomial.C a) = algebraMap K (TateDisk K r) a from f.commutes a]
      change algebraMap K (TateDisk K r) a⁻¹ * algebraMap K (TateDisk K r) a = 1
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    change b * f T = 1 - b * f (Polynomial.C a - T)
    rw [map_sub, mul_sub, hOne, sub_sub_cancel]
  exact isUnit_of_mul_isUnit_right (hProd.symm ▸ isUnit_one_sub_of_norm_lt_one hSmall)

/-- Good clearing data of a rational Euler system produce the actual
analytic connection on each smaller disk, with its polynomial equation. -/
theorem exists_clearedEulerMatrix_on_interior {d : ℕ} (hr : r < 1)
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1) :
    ∃ G : Matrix (Fin d) (Fin d) (TateDisk K r),
      ∀ i j, ofPolynomial T * G i j = ofPolynomial (U i j) := by
  let f : K[X] →ₐ[K] TateDisk K r := ofPolynomial
  let u := (isUnit_ofPolynomial_of_unit_constant hr T hT₀ hT).unit
  have hu : (u : TateDisk K r) = f T := (isUnit_ofPolynomial_of_unit_constant hr T hT₀ hT).unit_spec
  refine ⟨fun i j => (↑u⁻¹ : TateDisk K r) * f (U i j), fun i j => ?_⟩
  change f T * (↑u⁻¹ * f (U i j)) = _
  rw [← hu, ← mul_assoc, u.mul_inv, one_mul]

end EValuesFactorization.TateDisk

namespace EValuesFactorization

open TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ} {r : ℝ≥0} [Fact (0 < r)]

omit [CharZero K] in
/-- The centered formal equation of the cleared system is the Euler
equation of its analytic realization on the smaller disk. -/
theorem powerSeriesEuler_eq_of_cleared_interior
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (hUnit : IsUnit (TateDisk.ofPolynomial (r := r) T))
    (hG : ∀ i j, TateDisk.ofPolynomial T * G i j = TateDisk.ofPolynomial (U i j))
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    Y.map powerSeriesEuler = (TateDisk.taylor r).mapMatrix G * Y - Y * (PowerSeries.C K).mapMatrix M := by
  let τ := TateDisk.taylor (K := K) r
  let f : K[X] →ₐ[K] TateDisk K r := TateDisk.ofPolynomial
  have hTaylor (P : K[X]) : τ (f P) = (P : K⟦X⟧) :=
    taylor_coe r (show GaussPolynomial K r from P)
  have hMap : (T : K⟦X⟧) • τ.mapMatrix G = Polynomial.coeToPowerSeries.ringHom.mapMatrix U := by
    ext i j : 1
    change (T : K⟦X⟧) * τ (G i j) = (U i j : K⟦X⟧)
    rw [← hTaylor, ← map_mul, hG, hTaylor]
  have hTU : IsUnit (T : K⟦X⟧) := hTaylor T ▸ hUnit.map τ
  apply eq_sub_of_add_eq
  rw [← hMap, Matrix.smul_mul] at hEq
  ext i j : 1
  exact hTU.mul_left_cancel (congrArg (fun A : Matrix (Fin d) (Fin d) K⟦X⟧ => A i j) hEq)

set_option maxHeartbeats 2100000 in
/-- On each closed interior disk the analytic Euler realization and the
original cleared rational ordinary system have the same generic solution. -/
theorem gaussPointEulerFundamentalMatrix_eq_cleared_rational
    (T : K[X]) (hT : T ≠ 0) (U : Matrix (Fin d) (Fin d) K[X])
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (hUnit : IsUnit (TateDisk.ofPolynomial (r := r) T))
    (hG : ∀ i j, TateDisk.ofPolynomial T * G i j = TateDisk.ofPolynomial (U i j)) :
    let hr : 0 < r := Fact.out
    let E := CompletedGaussField K hr
    let ht := CompletedGaussField.isGaussPoint (K := K) hr
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    gaussPointEulerFundamentalMatrix ht G = gaussPointFundamentalMatrix hr (T * Polynomial.X) U := by
  let hr : 0 < r := Fact.out
  let E := CompletedGaussField K hr
  let t := CompletedGaussField.point (K := K) hr
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let τ := (TateDisk.taylor r).comp (translateToGaussPoint ht)
  let expandRational := rationalTaylorAt hr ht
  let f : K[X] →ₐ[K] TateDisk K r := TateDisk.ofPolynomial
  let z : E⟦X⟧ := PowerSeries.C E t + PowerSeries.X
  let ι := algebraMap K[X] (RatFunc K)
  let D := T * Polynomial.X
  let A : Matrix (Fin d) (Fin d) (RatFunc K) := fun i j => ι (U i j) / ι D
  let Y := gaussPointFundamentalMatrix hr D U
  have hD₀ : D ≠ 0 := mul_ne_zero hT Polynomial.X_ne_zero
  have hCleared (i j : Fin d) : ι (U i j) = ι D * A i j := by
    change ι (U i j) = ι D * (ι (U i j) / ι D)
    rw [mul_comm (ι D), div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hD₀))]
  have hTaylor (P : K[X]) : τ (f P) = polynomialTaylorAt t P :=
    taylor_translateToGaussPoint_coe ht (show GaussPolynomial K r from P)
  have hX : polynomialTaylorAt t (Polynomial.X : K[X]) = z := by
    change ((Polynomial.taylor t (Polynomial.map (algebraMap K E) (Polynomial.X : K[X]))) : E⟦X⟧) = _
    rw [Polynomial.map_X, Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  have hD : expandRational (ι D) = τ (f T) * z := by
    change expandRational (ι (T * Polynomial.X)) = _
    rw [rationalTaylorAt_algebraMap, map_mul, ← hTaylor, hX]
  have hMatrix : τ.mapMatrix G = z • expandRational.mapMatrix A := by
    ext i j : 1
    change τ (G i j) = z * expandRational (A i j)
    apply (hUnit.map τ).mul_left_cancel
    calc
      τ (f T) * τ (G i j) = τ (f (U i j)) := by rw [← map_mul, hG]
      _ = expandRational (ι (U i j)) := by rw [hTaylor, rationalTaylorAt_algebraMap]
      _ = τ (f T) * (z * expandRational (A i j)) := by rw [hCleared, map_mul, hD, mul_assoc]
  have hDiff := gaussPointFundamentalMatrix_derivative_eq_rationalTaylor hr A D hD₀ U hCleared
  have hEuler : z • formalMatrixDerivative Y = τ.mapMatrix G * Y := by
    rw [hDiff, ← Matrix.smul_mul, ← hMatrix]
  have hY₀ : (PowerSeries.constantCoeff E).mapMatrix Y = 1 :=
    formalFundamentalMatrix_constantCoeff _
  have ht₀ : t ≠ 0 := by
    intro h
    have hn := ht.nnnorm_eq
    change ‖t‖₊ = r at hn
    rw [h, nnnorm_zero] at hn
    exact hr.ne' hn.symm
  have hY := eq_localEulerFundamentalMatrix_mul_constantCoeff ht₀ (τ.mapMatrix G) Y hEuler
  rw [hY₀, map_one, mul_one] at hY
  exact hY.symm

/-- The inverse of a centered normalized reduction converges at least up
to the smaller of the ordinary radius and the unit radius. -/
theorem exists_matrixInverse_radius_ge_of_good_cleared_euler
    (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X])
    (hT₀ : ‖T.coeff 0‖₊ = 1) (hT : ∀ n, ‖T.coeff n‖₊ ≤ 1)
    (Y : Matrix (Fin d) (Fin d) K⟦X⟧) (M : Matrix (Fin d) (Fin d) K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hEq : (T : K⟦X⟧) • (Y.map powerSeriesEuler + Y * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Y) :
    ∃ Z : Matrix (Fin d) (Fin d) K⟦X⟧, Y * Z = 1 ∧ Z * Y = 1 ∧
      min 1 (matrixPowerSeriesRadius Y) ≤ matrixPowerSeriesRadius Z := by
  have hDet : PowerSeries.constantCoeff K Y.det = 1 := by
    rw [RingHom.map_det, hY₀, Matrix.det_one]
  obtain ⟨V, hV⟩ := (Matrix.isUnit_iff_isUnit_det Y).mpr
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hDet]; exact isUnit_one))
  let Z : Matrix (Fin d) (Fin d) K⟦X⟧ := ↑V⁻¹
  have hYZ : Y * Z = 1 := by rw [← hV]; exact V.mul_inv
  have hZY : Z * Y = 1 := by rw [← hV]; exact V.inv_mul
  refine ⟨Z, hYZ, hZY, ENNReal.le_of_forall_nnreal_lt fun s hs => ?_⟩
  by_cases hs₀ : s = 0
  · simp [hs₀]
  letI : Fact (0 < s) := ⟨pos_iff_ne_zero.mpr hs₀⟩
  obtain ⟨hs₁, hsY⟩ := lt_min_iff.mp hs
  have hSmall : s < 1 := by exact_mod_cast hs₁
  have hUnit := isUnit_ofPolynomial_of_unit_constant hSmall T hT₀ hT
  obtain ⟨G, hG⟩ := exists_clearedEulerMatrix_on_interior hSmall T U hT₀ hT
  have hEquation := powerSeriesEuler_eq_of_cleared_interior T U G hUnit hG Y M hEq
  obtain ⟨W, hYW, _, hRadius⟩ := exists_matrixInverse_of_lt_radius_of_euler G Y M
    (hDet.trans_ne one_ne_zero) hsY hEquation
  have hW : W = Z := by
    calc
      W = (Z * Y) * W := by rw [hZY, one_mul]
      _ = Z := by rw [mul_assoc, hYW, mul_one]
  rwa [hW] at hRadius

end EValuesFactorization
