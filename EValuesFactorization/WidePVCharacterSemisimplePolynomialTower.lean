import EValuesFactorization.ActualValueCharacterAdjointTower
import EValuesFactorization.NumericalCharacterSemisimpleTower
import EValuesFactorization.WidePVNumericalEvaluationTransition
import EValuesFactorization.WidePVSemisimpleCharacterStage

/-! The semisimple and polynomial factors on the original strict and broad
numerical stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVSemisimplePolynomialAlgebra (n : ℕ) : Algebra k₀ (Hₙ n) :=
  (Hₙ n).algebra
local instance widePVSemisimplePolynomialHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) :=
  widePVGroupHopf (P n)
local instance widePVSemisimplePolynomialDomain (n : ℕ) : IsDomain (Hₙ n) :=
  widePVGroup_isDomain (P n)
local instance widePVSemisimplePolynomialFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

set_option maxHeartbeats 2100000 in
/-- The charts and covers come from the same original arithmetic stages. -/
def HasWidePVCharacterSemisimplePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ) (n₀ : ℕ) : Prop :=
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  ∃ (p : ∀ n, Dₙ n →ₐ[k₀] k₀) (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ)
    (hev : ∀ n, Injective (ev n))
    (cl : ∀ n (u : (Hₙ n)ˣ), IsAlgebraicScalarExp (ev n (u : Hₙ n))),
    (∀ n, ev n = widePVActualNumericalEmbedding (P n) (p n)) ∧
    (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n) ∧
    HasNumericalCharacterSemisimplePolynomialTower ev hev cl A n₀
      (fun n m h t => IsWidePVNumericalTransition (P n) (P m) (hV h) t)

set_option maxHeartbeats 3600000 in
/-- Use the actual numerical embeddings to identify the marked arithmetic
comparisons, then form both factors on their common character-kernel union. -/
theorem HasWidePVCharacterKernelHopfTower.semisimplePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ) (n₀ : ℕ)
    (hTower : HasWidePVCharacterKernelHopfTower F P A hB hV)
    (hStage : ∀ n, HasFactorialAdjointCoverRealization F P hV n) :
    HasWidePVCharacterSemisimplePolynomialTower F P A hB hV n₀ := by
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  obtain ⟨p, ev, hev, cl, he, hp, hKernel⟩ := hTower
  let marked (n m : ℕ) (h : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m) : Prop :=
    IsWidePVNumericalTransition (P n) (P m) (hV h) t
  have hExists (n m : ℕ) (h : n ≤ m) : ∃ t : Hₙ n →ₐc[k₀] Hₙ m,
      (ev m).comp (t : Hₙ n →ₐ[k₀] Hₙ m) = ev n := by
    rw [he n, he m]
    exact (existsUnique_widePVNumericalEvaluationTransition F P hV p hp h).exists
  choose v hv using hExists
  have hMark {n m : ℕ} (h : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m) (ht : marked n m h t) :
      t = v n m h := by
    have htEval : (ev m).comp (t : Hₙ n →ₐ[k₀] Hₙ m) = ev n := by
      exact widePVNumericalEvaluation_comp_of_markedTransition F P hV p hp ev
        (fun a x => DFunLike.congr_fun (he a) x) h t ht
    exact BialgHom.ext fun x => hev m
      ((DFunLike.congr_fun htEval x).trans (DFunLike.congr_fun (hv n m h) x).symm)
  refine ⟨p, ev, hev, cl, he, hp, ?_⟩
  exact HasNumericalCharacterKernelHopfTower.semisimplePolynomialTower ev hev cl n₀
    marked hKernel (fun {n m} h => v n m h) (fun {n m} h => hv n m h) @hMark
    (fun n hDomain => nonempty_widePVSemisimpleCharacterStage F P ev hev cl (hStage n) hDomain)

set_option maxHeartbeats 2300000 in
/-- An actual value ring admits one original arithmetic tower for both
factors, with polynomial coordinates marked at any chosen stage. -/
theorem HasActualValueCharacterAdjointTower.semisimplePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (n₀ : ℕ)
    (h : HasActualValueCharacterAdjointTower A hB) :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (P : ∀ n, RamifiedFundamental (F n) 0) (hV : Monotone fun n => wideFrobeniusAlgebra (F n)),
      HasWidePVCharacterSemisimplePolynomialTower F P A hB hV n₀ := by
  obtain ⟨d, F, P, hV, hStage, hTower⟩ := h
  exact ⟨d, F, P, hV, HasWidePVCharacterKernelHopfTower.semisimplePolynomialTower
    F P A hB hV n₀ hTower hStage⟩

end

end EValuesFactorization
