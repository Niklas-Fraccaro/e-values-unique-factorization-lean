import EValuesFactorization.WidePVValueAlgebra
import EValuesFactorization.ExponentialLaurentStage

/-! Literal strict and broad value algebras and cofinal Frobenius stages. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

private theorem base_mem_exponentialAlgebra (c : k₀) : (c : ℂ) ∈ exponentialAlgebra := by
  have h := exponentialAlgebra.algebraMap_mem c
  exact h

/-- The strict value ring with its algebraic coefficient field. -/
def strictNumericalValueAlgebra : Subalgebra k₀ ℂ where
  __ := strictEValueSubring
  algebraMap_mem' c := exponentialAlgebra_le_strict (base_mem_exponentialAlgebra c)

/-- The broad value ring with its algebraic coefficient field. -/
def wideNumericalValueAlgebra : Subalgebra k₀ ℂ where
  __ := WideE.valueSubring
  algebraMap_mem' c := exponentialAlgebra_le_wide (base_mem_exponentialAlgebra c)

theorem exponentialAlgebra_le_strictNumerical : exponentialAlgebra ≤ strictNumericalValueAlgebra :=
  exponentialAlgebra_le_strict

theorem exponentialAlgebra_le_wideNumerical : exponentialAlgebra ≤ wideNumericalValueAlgebra :=
  exponentialAlgebra_le_wide

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private theorem numericalZeroFrameRelation {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : BroadArithmeticFrame ι) :
    Stage17ActualEulerFrameRelation kL F.system 0 (0 : Matrix ι ι A₀) := by
  intro z i j
  have hzero (a b : ι) : ((0 : Matrix ι ι A₀) a b).val.val = (0 : ℂ → ℂ) := rfl
  simp [hzero]

private theorem wideStageValues_le_strict_of_frame
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : Stage27ArithmeticFrame kL ι)
    (P : RamifiedFundamental (strictFrame_toBroad F) 0) :
    wideStageValues (wideFrobeniusAlgebra (strictFrame_toBroad F)) ≤ strictNumericalValueAlgebra := by
  intro x hx
  have hx' : x ∈ Set.range (fun u => (widePVFiberEmbedding P u : ℂ)) := by
    rw [widePVFiberEmbedding_range P]
    exact hx
  obtain ⟨u, rfl⟩ := hx'
  exact (strictPVFiberEmbedding P u).property

/-- The broad numerical tower simultaneously exhausts the value ring and
contains the prefactors for both signs of every exponential phase. -/
theorem exists_wideNumericalFrobeniusTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ wideNumericalValueAlgebra) ∧
      (∀ a : wideNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∀ a : k₀, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, F, hmono, hcover⟩ := exists_wideFrobeniusTower
  let P n := Classical.choice ((F n).exists_ramifiedFundamental 0 (numericalZeroFrameRelation (F n)))
  refine ⟨d, F, P, hmono, fun n => wideStageValues_le (wideFrobeniusAlgebra (F n)), ?_, ?_⟩
  · intro a
    obtain ⟨f, hf⟩ := wideLaurentEvaluation_surjective (show WideE.valueSubring from a)
    obtain ⟨n, hn⟩ := hcover f
    exact ⟨n, f, hn, congrArg Subtype.val hf⟩
  · intro a
    obtain ⟨m, hm⟩ := hcover (wideLaurentExponential a)
    obtain ⟨n, hn⟩ := hcover (wideLaurentExponential (-a))
    exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

/-- The strict numerical tower simultaneously exhausts the strict value ring
and contains the prefactors for both signs of every exponential phase. -/
theorem exists_strictNumericalFrobeniusTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ strictNumericalValueAlgebra) ∧
      (∀ a : strictNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∀ a : k₀, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, F, hmono, hcover⟩ := exists_strictFrobeniusTower
  let G n := strictFrame_toBroad (F n)
  let P n := Classical.choice ((G n).exists_ramifiedFundamental 0 (numericalZeroFrameRelation (G n)))
  refine ⟨d, G, P, hmono, fun n => wideStageValues_le_strict_of_frame (F n) (P n), ?_, ?_⟩
  · intro a
    obtain ⟨f, hf, heval⟩ := (strictEValue_iff_at_one _).mp a.property
    let u : strictInWideLaurent := ⟨restrictWide (isWideEFunction_of_strict hf),
      ⟨f, hf, 0, fun z => by simp⟩⟩
    obtain ⟨n, hn⟩ := hcover u
    exact ⟨n, u.val, hn, heval⟩
  · intro a
    let f : strictInWideLaurent := ⟨wideLaurentExponential a, wideLaurentExponential_hasStrictNumerator a⟩
    let g : strictInWideLaurent := ⟨wideLaurentExponential (-a), wideLaurentExponential_hasStrictNumerator (-a)⟩
    obtain ⟨m, hm⟩ := hcover f
    obtain ⟨n, hn⟩ := hcover g
    exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

end

end EValuesFactorization
