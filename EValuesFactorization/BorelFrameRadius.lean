import EValuesFactorization.NumberFieldLaurentEulerRadius
import EValuesFactorization.NumberFieldLaurentExceptional
import EValuesFactorization.FourierRadiusCommonBudget

/-! Radius comparison for regular Borel Frobenius matrices. -/

noncomputable section

open Filter HahnSeries NumberField Polynomial StrictEUnit
open scoped LaurentSeries Matrix PowerSeries ENNReal NNReal Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

local notation "ι" => Fin (d + 1)
local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)

set_option maxHeartbeats 1300000 in
/-- A radius dominating the capped Frobenius radius inherits the generic
defect budget of a regular clearing. -/
theorem ordinaryLaurentDefectBudget_of_frameRadiusLe
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix ι ι K[X])
    (Y : (Matrix ι ι S)ˣ) (M : Matrix ι ι K)
    (hY : algebraMap K[X] S T • (Y.val.map laurentEuler + Y.val * (C₀).mapMatrix M) =
      (algebraMap K[X] S).mapMatrix U * Y.val)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (R : FinitePlace K → ℝ≥0∞) (hRadius : ∀ v, ENNReal.ofReal (numberFieldLaurentOrdinaryRadius Y v) ≤ R v) :
    let b (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q, fourierOrdinaryRadiusDefect 1 (R v)
    let g (q : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) q, numberFieldConnectionDefect (T * X) U v
    (∀ v, 0 < R v) ∧
      ((∃ B, ∀ q, g q ≤ B) → ∃ B, ∀ q, b q ≤ B) ∧
      ((g =o[atTop] fun n => Real.log (n : ℝ)) → b =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  intro b g
  let r (v : FinitePlace K) := ENNReal.ofReal (numberFieldLaurentOrdinaryRadius Y v)
  have hPos (v : FinitePlace K) : 0 < numberFieldLaurentOrdinaryRadius Y v :=
    finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler v T U hT₀ Y M hY hSplit hRat
  have hr (v : FinitePlace K) : 0 < r v := ENNReal.ofReal_pos.mpr (hPos v)
  let D := max (T * X).natDegree ((Finset.univ : Finset (ι × ι)).sup fun ij => (U ij.1 ij.2).natDegree)
  have hU (i j : ι) : (U i j).natDegree ≤ D :=
    (Finset.le_sup (f := fun ij : ι × ι => (U ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))).trans
      (le_max_right _ _)
  obtain ⟨bad, hBad⟩ := exists_finitePlace_laurent_euler_radius_comparison T hT₀ U D
    (le_max_left _ _) hU Y M hY hSplit hRat
  let C : ℝ := ((d + 1) * ((d + 1) * (d + 1)) : ℕ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hComp (v : FinitePlace K) (hv : v ∉ bad) :
      fourierOrdinaryRadiusDefect 1 (r v) ≤ C * numberFieldConnectionDefect (T * X) U v := by
    change fourierOrdinaryRadiusDefect 1 (ENNReal.ofReal (numberFieldLaurentOrdinaryRadius Y v)) ≤ _
    rw [fourierOrdinaryRadiusDefect_ofReal zero_lt_one (hPos v)]
    exact (hBad v hv).2.2.1
  let places := finitePlacesUpTo (numberFieldPrimeFiber K)
  have hR v : 0 < R v := (hr v).trans_le (hRadius v)
  have hMono := fourierOrdinaryRadiusDefectBudget_of_le_radius places ∅ (fun _ => 1)
    r R hr hR (fun v _ => hRadius v)
  have hnn₁ (v : FinitePlace K) : 0 ≤ numberFieldConnectionDefect (T * X) U v := radiusDefect_nonneg _ _
  have hnn₂ (v : FinitePlace K) : 0 ≤ fourierOrdinaryRadiusDefect 1 (r v) :=
    fourierOrdinaryRadiusDefect_nonneg 1 (hr v)
  refine ⟨hR, fun h => ?_, fun h => ?_⟩
  · exact hMono.1 (bounded_defectBudget_of_comparison bad _ _ C hC hnn₁ hnn₂ hComp places h)
  · exact hMono.2 (littleO_defectBudget_of_comparison bad _ _ C hC hnn₁ hnn₂ hComp places h)

end EValuesFactorization
