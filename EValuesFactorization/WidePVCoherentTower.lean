import EValuesFactorization.WidePVNumericalTransitions
import EValuesFactorization.CompatibleNumericalCharts
import EValuesFactorization.WidePVValueAlgebra

/-! Compatible algebraic points for the actual Frobenius value stages. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ}
  (F : ∀ n, BroadArithmeticFrame (Fin (d n))) (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

/-- A nested sequence of actual Frobenius algebras admits compatible numerical
charts, through any prescribed first point. -/
theorem exists_coherentWidePVNumericalCharts (hmono : Monotone Vₙ) (p₀ : Dₙ 0 →ₐ[k₀] k₀) :
    letI : ∀ n, HopfAlgebra k₀ (Hₙ n) := fun n => widePVGroupHopf (P n)
    ∃ (j : ∀ n, Hₙ n →ₐc[k₀] Hₙ (n + 1)) (p : ∀ n, Dₙ n →ₐ[k₀] k₀), p 0 = p₀ ∧
      (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hmono n.le_succ))) = p n) ∧
      (∀ n, Function.Injective (j n)) ∧
      ∀ (n : ℕ) (v : Dₙ n),
        widePVActualNumericalChart (P (n + 1)) (p (n + 1))
          (Subalgebra.inclusion (wideStageValues_mono (hmono n.le_succ)) v) =
          j n (widePVActualNumericalChart (P n) (p n) v) := by
  letI : ∀ n, HopfAlgebra k₀ (Hₙ n) := fun n => widePVGroupHopf (P n)
  letI : ∀ n, IsDomain (Hₙ n) := fun n => widePVGroup_isDomain (P n)
  letI : ∀ n, Algebra.FiniteType k₀ (Hₙ n) := fun n => widePVGroup_finiteType (P n)
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  let f (n : ℕ) : Dₙ n →ₐ[k₀] Dₙ (n + 1) := Subalgebra.inclusion (wideStageValues_mono (hmono n.le_succ))
  let p₁ (n : ℕ) : Dₙ n →ₐ[k₀] k₀ :=
    (Bialgebra.counitAlgHom k₀ (Hₙ n)).comp (widePVValueAlgEquiv (P n)).toAlgHom
  exact exists_compatibleNumericalCharts (V := fun n => ↥(Dₙ n)) (H := fun n => ↥(Hₙ n))
    f (fun n => Subalgebra.inclusion_injective (wideStageValues_mono (hmono n.le_succ))) p₀ p₁
    (fun n p => widePVActualNumericalChart (F := F n) (Y := 0) (P n) p)
    (fun n => exists_widePVNumericalTransition
      (F := F n) (G := F (n + 1)) (Y := 0) (Z := 0)
      (P n) (P (n + 1)) (hmono n.le_succ))

end

end EValuesFactorization
