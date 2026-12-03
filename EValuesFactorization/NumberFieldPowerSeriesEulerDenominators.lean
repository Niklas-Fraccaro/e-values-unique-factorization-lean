import EValuesFactorization.NumberFieldLaurentNilpotent
import EValuesFactorization.TateLaurentPolynomialEval

/-! Apply the number-field coefficient estimate in the normalized power-series gauge. -/

noncomputable section

open HahnSeries NumberField Filter StrictEUnit
open scoped LaurentSeries Matrix Polynomial PowerSeries Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "S" => LaurentSeries K
local notation "P" => PowerSeries K

def powerSeriesEulerLaurentUnit (Z : (Matrix ι ι P)ˣ) : (Matrix ι ι S)ˣ :=
  Units.map (ofPowerSeries ℤ K).mapMatrix.toMonoidHom Z

omit [NumberField K] in
/-- The normalized power-series Euler equation gives the same equation
for the Laurent realization of the frame. -/
theorem powerSeriesEulerLaurentUnit_equation
    (T : K[X]) (U : Matrix ι ι K[X]) (Z : (Matrix ι ι P)ˣ) (M : Matrix ι ι K)
    (hZ : (T : P) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) :
    let Y := (powerSeriesEulerLaurentUnit Z).val
    algebraMap K[X] S T • (Y.map laurentEuler + Y * (HahnSeries.C : K →+* S).mapMatrix M) =
      (algebraMap K[X] S).mapMatrix U * Y := by
  let e : P →+* S := ofPowerSeries ℤ K
  let φ : Matrix ι ι P →+* Matrix ι ι S := e.mapMatrix
  have hEmbed (f : K[X]) : e (f : P) = algebraMap K[X] S f := rfl
  have hEuler : φ (Z.val.map powerSeriesEuler) = (φ Z.val).map laurentEuler :=
    Matrix.ext fun i j => ofPowerSeries_powerSeriesEuler (Z.val i j)
  have hC : φ ((PowerSeries.C K).mapMatrix M) = (HahnSeries.C : K →+* S).mapMatrix M :=
    Matrix.ext fun i j => ofPowerSeries_C (M i j)
  have hU : φ (Polynomial.coeToPowerSeries.ringHom.mapMatrix U) =
      (algebraMap K[X] S).mapMatrix U := Matrix.ext fun i j => hEmbed (U i j)
  have hScale (a : P) (V : Matrix ι ι P) : φ (a • V) = e a • φ V :=
    Matrix.ext fun i j => e.map_mul a (V i j)
  have h := congrArg φ hZ
  rw [hScale, map_add, map_mul, map_mul, hEmbed, hEuler, hC, hU] at h
  exact h

/-- The strict and broad denominator bounds for a normalized nilpotent frame
are controlled by the unit Gauss defect of its polynomial clearing. -/
theorem numberField_powerSeries_denominators_of_nilpotentEulerFrame
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X]) (Z : (Matrix ι ι P)ˣ)
    (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : (T : P) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val) :
    let Y := powerSeriesEulerLaurentUnit Z
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect (T * Polynomial.X) U v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  let D := max (T * Polynomial.X).natDegree (Finset.univ.sup (fun ij : ι × ι => (U ij.1 ij.2).natDegree))
  have hT : (T * Polynomial.X).natDegree ≤ D := le_max_left _ _
  have hU (i j : ι) : (U i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun ij : ι × ι => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))).trans
      (le_max_right _ _)
  exact numberField_laurent_denominators_of_nilpotent_residue T hT₀ U D hT hU
    (powerSeriesEulerLaurentUnit Z) M hNil (powerSeriesEulerLaurentUnit_equation T U Z M hZ)

/-- A pointwise comparison of defects transfers both prefix growth bounds
from the original connection to the normalized nilpotent frame. -/
theorem numberField_powerSeries_denominators_of_dominatedEulerDefect
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X]) (Z : (Matrix ι ι P)ˣ)
    (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hZ : (T : P) • (Z.val.map powerSeriesEuler + Z.val * (PowerSeries.C K).mapMatrix M) =
      Polynomial.coeToPowerSeries.ringHom.mapMatrix U * Z.val)
    (defect : FinitePlace K → ℝ)
    (hDefect : ∀ v, numberFieldConnectionDefect (T * Polynomial.X) U v ≤ defect v) :
    let Y := powerSeriesEulerLaurentUnit Z
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n, defect v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  let actual (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
    numberFieldConnectionDefect (T * Polynomial.X) U v
  let control (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n, defect v
  have hLe (n : ℕ) : actual n ≤ control n := Finset.sum_le_sum fun v _ => hDefect v
  have hNonneg (n : ℕ) : 0 ≤ actual n :=
    Finset.sum_nonneg fun v _ => radiusDefect_nonneg 1 (numberFieldConnectionGenericRadius (T * Polynomial.X) U v)
  have hBigO : actual =O[atTop] control :=
    Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (hNonneg n), Real.norm_of_nonneg ((hNonneg n).trans (hLe n))]
      exact hLe n)
  obtain ⟨s, D, hD, hInt, hStrict, hWide⟩ :=
    numberField_powerSeries_denominators_of_nilpotentEulerFrame T hT₀ U Z M hNil hZ
  refine ⟨s, D, hD, hInt, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    exact hStrict ⟨B, fun n => (hLe n).trans (hB n)⟩
  · intro hSmall
    exact hWide (hBigO.trans_isLittleO hSmall)

end EValuesFactorization
