import EValuesFactorization.GaussDerivativeBound
import EValuesFactorization.GenericConnectionCoefficients
import EValuesFactorization.VisibleCompanionRadius

/-! The exact visible radius for the pinned generic fundamental matrix of a
rational companion system. -/

noncomputable section

open Polynomial StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

private theorem scalarSeries_nnnorm {F : Type*} [NontriviallyNormedField F] (a : ℕ → F) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars F a n‖₊ = ‖a n‖₊ :=
  NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm F a n)

/-- The first-order system of a monic scalar ordinary differential equation,
written using the successive derivatives as coordinates. -/
def rationalCompanionMatrix {K : Type*} [Field K] {d : ℕ} (c : Fin (d + 1) → RatFunc K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (RatFunc K) :=
  fun i j => Fin.lastCases (c j) (fun k : Fin d => if k.succ = j then 1 else 0) i

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  {d : ℕ} {r : ℝ≥0}

private def asRationalGauss (hr : 0 < r) (f : RatFunc K) : GaussRationalField K hr := f

/-- The largest coefficient rate for the rational companion system at Gauss radius `r`. -/
def gaussCompanionRate (hr : 0 < r) (c : Fin (d + 1) → RatFunc K) : ℝ≥0 :=
  differentialCompanionRate (asRationalGauss hr ∘ c)

omit [CharZero K] in
private theorem gaussRational_norm_algebraMap (hr : 0 < r) (x : K) :
    ‖algebraMap K (GaussRationalField K hr) x‖ = ‖x‖ := by
  have h := GaussRationalField.nnnorm_eval₂_point hr (Polynomial.C x)
  rw [Polynomial.eval₂_C, gaussNNNorm_C] at h
  exact congrArg NNReal.toReal h

private def gaussRationalPadicNormedAlgebra (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hr : 0 < r) : NormedAlgebra ℚ_[p] (GaussRationalField K hr) := by
  letI : Algebra ℚ_[p] (GaussRationalField K hr) :=
    Algebra.compHom (GaussRationalField K hr) (algebraMap ℚ_[p] K)
  refine { ‹Algebra ℚ_[p] (GaussRationalField K hr)› with norm_smul_le := ?_ }
  intro a z
  rw [Algebra.smul_def]
  change ‖algebraMap K (GaussRationalField K hr) (algebraMap ℚ_[p] K a) * z‖ ≤ ‖a‖ * ‖z‖
  rw [norm_mul, gaussRational_norm_algebraMap, norm_algebraMap']

omit [CharZero K] in
private theorem sum_companion_eq (c : Fin (d + 1) → RatFunc K) (hr : 0 < r)
    (v : Fin (d + 1) → GaussRationalField K hr) (j : Fin (d + 1)) :
    (∑ i, v i * asRationalGauss hr (rationalCompanionMatrix c i j)) =
      companionShift v j + v (Fin.last d) * asRationalGauss hr (c j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [rationalCompanionMatrix, Fin.lastCases_last, Fin.lastCases_castSucc]
  congr 1
  have h (i : Fin d) : asRationalGauss hr (if i.succ = j then (1 : RatFunc K) else 0) =
      (if i.succ = j then (1 : GaussRationalField K hr) else 0) := by split_ifs <;> rfl
  simp only [h, mul_ite, mul_one, mul_zero]
  cases j using Fin.cases with
  | zero => simp [companionShift]
  | succ j => simp [companionShift]

omit [CharZero K] in
private theorem differentialCompanionCoefficient_eq_matrixConnectionSequence (hr : 0 < r)
    (c : Fin (d + 1) → RatFunc K) (n : ℕ) (i j : Fin (d + 1)) :
    differentialCompanionCoefficient (gaussRationalDerivative hr)
      (asRationalGauss hr ∘ c) n j i = asRationalGauss hr
        (matrixConnectionSequence stage14_rationalOrdinaryDerivation (rationalCompanionMatrix c) n i j) := by
  induction n generalizing j with
  | zero =>
    simp only [differentialCompanionCoefficient, Function.iterate_zero_apply, matrixConnectionSequence,
      Matrix.one_apply, eq_comm]
    split_ifs <;> rfl
  | succ n ih =>
    simp only [differentialCompanionCoefficient, Function.iterate_succ_apply', differentialCompanion,
      matrixConnectionSequence, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
    let v := fun j => asRationalGauss hr (matrixConnectionSequence stage14_rationalOrdinaryDerivation
      (rationalCompanionMatrix c) n i j)
    have hv : (differentialCompanion (gaussRationalDerivative hr)
        (asRationalGauss hr ∘ c))^[n] (fun k => if k = i then 1 else 0) = v :=
      funext ih
    rw [hv, add_assoc, Function.comp_apply, ← sum_companion_eq c hr v j]
    rfl

private theorem matrixPowerSeriesRadius_gaussPoint_eq_companion (hr : 0 < r)
    (c : Fin (d + 1) → RatFunc K) (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * rationalCompanionMatrix c i j) :
    matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) =
      differentialCompanionTaylorRadius (gaussRationalDerivative hr)
        (asRationalGauss hr ∘ c) := by
  unfold matrixPowerSeriesRadius differentialCompanionTaylorRadius
  rw [iInf_comm]
  refine congrArg iInf (funext fun j => congrArg iInf (funext fun i => ?_))
  change (FormalMultilinearSeries.ofScalars (CompletedGaussField K hr) (fun n =>
    PowerSeries.coeff _ n (gaussPointFundamentalMatrix hr T U i j))).radius = _
  rw [FormalMultilinearSeries.radius_eq_liminf, FormalMultilinearSeries.radius_eq_liminf]
  congr 2
  funext n
  rw [scalarSeries_nnnorm, scalarSeries_nnnorm, coeff_gaussPointFundamentalMatrix hr T hT U,
    ← divided_rationalConnectionSequence_eq_cleared_quotient _ T hT U hClear,
    differentialCompanionCoefficient_eq_matrixConnectionSequence hr c]
  let a := matrixConnectionSequence stage14_rationalOrdinaryDerivation (rationalCompanionMatrix c) n i j
  have hEmbed : ‖completedGaussEmbed hr ((n.factorial : RatFunc K)⁻¹ * a)‖₊ =
      ‖asRationalGauss hr a / (n.factorial : GaussRationalField K hr)‖₊ := by
    rw [div_eq_inv_mul]
    exact UniformSpace.Completion.nnnorm_coe _
  rw [hEmbed]

/-- Whenever the largest coefficient rate exceeds the inverse Gauss radius,
the actual capped radius of a cleared companion system is the factorial
radius divided by that coefficient rate, with the original cap. -/
theorem gaussPointMatrixCappedRadius_eq_visible_companion
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (x : ℝ)
    (c : Fin (d + 1) → RatFunc K) (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * rationalCompanionMatrix c i j)
    (hRate : let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
      (Real.exp x).toNNReal⁻¹ < gaussCompanionRate hr c) :
    let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
    let s := gaussCompanionRate hr c
    gaussPointMatrixCappedRadius T U x = min (ENNReal.ofReal (Real.exp x))
      ((padicFactorialRadius p / s : ℝ≥0) : ℝ≥0∞) := by
  let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
  letI := gaussRationalPadicNormedAlgebra (K := K) p hr
  unfold gaussPointMatrixCappedRadius
  rw [matrixPowerSeriesRadius_gaussPoint_eq_companion hr c T hT U hClear,
    differentialCompanionTaylorRadius_eq_of_lt p _ _ hRate (nnnorm_gaussRationalDerivative_le hr)]
  rfl

private theorem factorialRadius_le_one (p : ℕ) [Fact p.Prime] : padicFactorialRadius p ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  unfold padicFactorialRadius
  exact NNReal.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le)
    (neg_nonpos.mpr (one_div_nonneg.mpr (sub_nonneg.mpr hpR)))

/-- A generic radius below the factorial threshold for a rational companion
system implies that a coefficient rate exceeds the scalar derivation bound. -/
theorem inv_lt_gaussCompanionRate_of_visible
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (x : ℝ)
    (c : Fin (d + 1) → RatFunc K) (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * rationalCompanionMatrix c i j)
    (hVisible : gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x)) :
    let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
    (Real.exp x).toNNReal⁻¹ < gaussCompanionRate hr c := by
  let ρ := (Real.exp x).toNNReal
  let hr : 0 < ρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  let s := gaussCompanionRate hr c
  letI := gaussRationalPadicNormedAlgebra (K := K) p hr
  have hω : (padicFactorialRadius p : ℝ≥0∞) ≤ 1 := by exact_mod_cast factorialRadius_le_one p
  have hCap : (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x) ≤
      ENNReal.ofReal (Real.exp x) := by
    simpa only [one_mul] using mul_le_mul_right' hω (ENNReal.ofReal (Real.exp x))
  have hρ : ENNReal.ofReal (Real.exp x) = (ρ : ℝ≥0∞) := rfl
  change ρ⁻¹ < s
  apply lt_of_not_ge
  intro hs
  apply (not_le_of_gt hVisible)
  unfold gaussPointMatrixCappedRadius
  refine le_min hCap ?_
  rw [matrixPowerSeriesRadius_gaussPoint_eq_companion hr c T hT U hClear, hρ, ← ENNReal.coe_mul]
  rw [← div_inv_eq_mul (padicFactorialRadius p) ρ]
  exact factorial_div_le_differentialCompanionTaylorRadius p _ _ (inv_pos.mpr hr) le_rfl
    (nnnorm_gaussRationalDerivative_le hr) hs

/-- A generic radius below the factorial threshold for a rational companion
system determines the exact root of a coefficient by the visible formula. -/
theorem gaussPointMatrixCappedRadius_eq_visible_companion_of_lt
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (x : ℝ)
    (c : Fin (d + 1) → RatFunc K) (T : K[X]) (hT : T ≠ 0)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (hClear : ∀ i j, algebraMap K[X] (RatFunc K) (U i j) =
      algebraMap K[X] (RatFunc K) T * rationalCompanionMatrix c i j)
    (hVisible : gaussPointMatrixCappedRadius T U x <
      (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x)) :
    let hr := Real.toNNReal_pos.mpr (Real.exp_pos x)
    let s := gaussCompanionRate hr c
    gaussPointMatrixCappedRadius T U x = ((padicFactorialRadius p / s : ℝ≥0) : ℝ≥0∞) := by
  let ρ := (Real.exp x).toNNReal
  let hr : 0 < ρ := Real.toNNReal_pos.mpr (Real.exp_pos x)
  let s := gaussCompanionRate hr c
  have hω : (padicFactorialRadius p : ℝ≥0∞) ≤ 1 := by exact_mod_cast factorialRadius_le_one p
  have hCap : (padicFactorialRadius p : ℝ≥0∞) * ENNReal.ofReal (Real.exp x) ≤
      ENNReal.ofReal (Real.exp x) := by
    simpa only [one_mul] using mul_le_mul_right' hω (ENNReal.ofReal (Real.exp x))
  have hρ : ENNReal.ofReal (Real.exp x) = (ρ : ℝ≥0∞) := rfl
  have hRate : ρ⁻¹ < s := inv_lt_gaussCompanionRate_of_visible p x c T hT U hClear hVisible
  have hs : 0 < s := (inv_pos.mpr hr).trans hRate
  change gaussPointMatrixCappedRadius T U x = ((padicFactorialRadius p / s : ℝ≥0) : ℝ≥0∞)
  rw [gaussPointMatrixCappedRadius_eq_visible_companion p x c T hT U hClear hRate, min_eq_right]
  refine le_trans ?_ hCap
  rw [hρ, ← ENNReal.coe_mul, ENNReal.coe_le_coe, div_eq_mul_inv]
  have hInv : s⁻¹ ≤ ρ := by
    rw [← inv_inv ρ]
    exact (inv_le_inv₀ hs (inv_pos.mpr hr)).mpr hRate.le
  exact mul_le_mul_left' hInv _

omit [CharZero K] in
/-- At any Gauss point where the coefficient rate is positive it is the
appropriately weighted root of a nonzero coefficient. -/
theorem exists_gaussCompanionRate_eq (hr : 0 < r) (c : Fin (d + 1) → RatFunc K)
    (hs : 0 < gaussCompanionRate hr c) :
    ∃ i : Fin (d + 1), c i ≠ 0 ∧ gaussCompanionRate hr c =
      (gaussRationalNNNorm hr (c i)) ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)) := by
  classical
  change 0 < Finset.univ.sup (fun i : Fin (d + 1) =>
    gaussRationalNNNorm hr (c i) ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ))) at hs
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun i : Fin (d + 1) => gaussRationalNNNorm hr (c i) ^ (1 / ((d + 1 - (i : ℕ) : ℕ) : ℝ)))
  refine ⟨i, ?_, hi⟩
  intro h
  have hk : (0 : ℝ) < ((d + 1 - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
  exact hs.ne' (by rw [hi, h, map_zero, NNReal.zero_rpow (one_div_ne_zero hk.ne')])

end EValuesFactorization
