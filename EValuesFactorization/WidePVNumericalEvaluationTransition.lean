import EValuesFactorization.WidePVAdjointFactorialLocalization
import EValuesFactorization.WidePVNumericalTransitions

/-! Compatible points determine the numerical transition of any two
actual stages, including nonadjacent stages in the cofinal cover argument. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVEvaluationTransitionStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) :=
  widePVGroupHopf (P n)

local instance widePVEvaluationTransitionStageAlgebra (n : ℕ) : Algebra k₀ (Hₙ n) :=
  (Hₙ n).algebra

set_option maxHeartbeats 2300000 in
/-- The higher numerical embedding identifies the unique Hopf map attached
to the original inclusion of two stages. Every marked arithmetic comparison
of these stages has the same numerical effect. -/
theorem existsUnique_widePVNumericalEvaluationTransition
    (hV : Monotone Vₙ) (p : ∀ n, Dₙ n →ₐ[k₀] k₀)
    (hP : ∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n)
    {n m : ℕ} (h : n ≤ m) :
    ∃! t : Hₙ n →ₐc[k₀] Hₙ m,
      (widePVActualNumericalEmbedding (P m) (p m)).comp (t : Hₙ n →ₐ[k₀] Hₙ m) =
        widePVActualNumericalEmbedding (P n) (p n) := by
  obtain ⟨t, _, ht⟩ := exists_widePVNumericalTransition
    (F := F n) (G := F m) (Y := 0) (Z := 0) (P n) (P m) (hV h)
  let ev (a : ℕ) : Hₙ a →ₐ[k₀] ℂ := widePVActualNumericalEmbedding (P a) (p a)
  have hEval : (ev m).comp (t : Hₙ n →ₐ[k₀] Hₙ m) = ev n :=
    widePVNumericalEvaluation_comp_of_markedTransition F P hV p hP ev (fun _ _ => rfl) h t ht
  refine ⟨t, hEval, fun v hv => ?_⟩
  apply BialgHom.ext
  intro x
  apply widePVActualNumericalEmbedding_injective (P m) (p m)
  exact (DFunLike.congr_fun hv x).trans (DFunLike.congr_fun hEval x).symm

end

end EValuesFactorization
