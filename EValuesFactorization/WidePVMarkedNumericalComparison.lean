import EValuesFactorization.ActualCoverNumericalTransition
import EValuesFactorization.WidePVNumericalEmbedding

/-! A marked transition at any later stage preserves the numerical
embeddings of the same selected tower. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing
attribute [local instance 3000] originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- Compatibility on successors suffices for all inclusions of a nested
family of value subalgebras. -/
theorem subalgebra_points_comp_of_le {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : ℕ → Subalgebra k A) (hS : Monotone S)
    (p : ∀ n, S n →ₐ[k] k)
    (hP : ∀ n, (p (n + 1)).comp (Subalgebra.inclusion (hS n.le_succ)) = p n)
    {n m : ℕ} (h : n ≤ m) :
    (p m).comp (Subalgebra.inclusion (hS h)) = p n := by
  induction m, h using Nat.le_induction with
  | base => exact AlgHom.ext fun x => rfl
  | succ m hm ih =>
    let a : S n →ₐ[k] S m := Subalgebra.inclusion (hS hm)
    let b : S m →ₐ[k] S (m + 1) := Subalgebra.inclusion (hS m.le_succ)
    change (p (m + 1)).comp (b.comp a) = p n
    rw [← AlgHom.comp_assoc, show (p (m + 1)).comp b = p m from hP m]
    exact ih

private theorem eval_comp_of_marked_chart
    {A B C V : Type*} (a : A ≃ B) (t : B → C) (f : B → V) (g : C → V) (b : A → C)
    (hChart : ∀ x, b x = t (a x)) (hEval : ∀ x, g (b x) = f (a x)) (y : B) :
    g (t y) = f y := by
  let x := a.symm y
  have hx : a x = y := a.apply_symm_apply y
  calc
    g (t y) = g (t (a x)) := congrArg (fun u => g (t u)) hx.symm
    _ = g (b x) := congrArg g (hChart x).symm
    _ = f (a x) := hEval x
    _ = f y := congrArg f hx

local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ} {Y₀ : Matrix ι ι A₀} {Y₁ : Matrix κ κ A₀}
  (P : RamifiedFundamental F Y₀) (U : RamifiedFundamental G Y₁)

local notation "S" => wideFrobeniusAlgebra F
local notation "T" => wideFrobeniusAlgebra G
local notation "D₀" => wideStageValues S
local notation "D₁" => wideStageValues T
local notation "H₀" => widePVGroup P
local notation "H₁" => widePVGroup U

private def sourceNumericalChart (p : D₀ →ₐ[k₀] k₀) : D₀ ≃ H₀ :=
  (widePVActualNumericalChart P p).toEquiv

private def targetNumericalChart (hST : S ≤ T) (z : D₁ →ₐ[k₀] k₀) : D₀ → H₁ :=
  fun x => widePVActualNumericalChart U z (Subalgebra.inclusion (wideStageValues_mono hST) x)

private theorem targetNumericalChart_marked
    (hST : S ≤ T) (p : D₀ →ₐ[k₀] k₀) (z : D₁ →ₐ[k₀] k₀)
    (hp : z.comp (Subalgebra.inclusion (wideStageValues_mono hST)) = p)
    (t : H₀ →ₐ[k₀] H₁) (ht : IsWidePVNumericalTransition P U hST t) (x : D₀) :
    targetNumericalChart U hST z x = t (sourceNumericalChart P p x) :=
  ht p z hp x

private theorem targetNumericalChart_value
    (hST : S ≤ T) (p : D₀ →ₐ[k₀] k₀) (z : D₁ →ₐ[k₀] k₀) (x : D₀) :
    widePVActualNumericalEmbedding U z (targetNumericalChart U hST z x) =
      widePVActualNumericalEmbedding P p (sourceNumericalChart P p x) := by
  let i : D₀ →ₐ[k₀] D₁ := Subalgebra.inclusion (wideStageValues_mono hST)
  let lower : ℂ := widePVActualNumericalEmbedding P p (sourceNumericalChart P p x)
  let upper : ℂ := widePVActualNumericalEmbedding U z (targetNumericalChart U hST z x)
  have hUpper : upper = (i x : ℂ) := widePVActualNumericalEmbedding_chart U z (i x)
  have hLower : lower = (x : ℂ) := widePVActualNumericalEmbedding_chart P p x
  have hInclusion : (i x : ℂ) = (x : ℂ) := Subalgebra.coe_inclusion (wideStageValues_mono hST) x
  change upper = lower
  exact hUpper.trans (hInclusion.trans hLower.symm)

/-- A marked transition preserves the complex value of each group coordinate. -/
theorem widePVNumericalEmbedding_apply_of_markedTransition
    (hST : S ≤ T) (p : D₀ →ₐ[k₀] k₀) (z : D₁ →ₐ[k₀] k₀)
    (hp : z.comp (Subalgebra.inclusion (wideStageValues_mono hST)) = p)
    (t : H₀ →ₐ[k₀] H₁) (ht : IsWidePVNumericalTransition P U hST t) (y : H₀) :
    let f : H₀ → ℂ := widePVActualNumericalEmbedding P p
    let g : H₁ → ℂ := widePVActualNumericalEmbedding U z
    let forward : H₀ → H₁ := t
    g (forward y) = f y := by
  intro f g forward
  refine @eval_comp_of_marked_chart D₀ H₀ H₁ ℂ (sourceNumericalChart P p)
    forward f g (targetNumericalChart U hST z) ?_ ?_ y
  · exact targetNumericalChart_marked P U hST p z hp t ht
  · exact targetNumericalChart_value P U hST p z

/-- The proper-quotient realization's marked numerical transition
commutes with the literal complex embeddings at both original indices. -/
theorem widePVNumericalEmbedding_comp_of_markedTransition
    (hST : S ≤ T) (p : D₀ →ₐ[k₀] k₀) (z : D₁ →ₐ[k₀] k₀)
    (hp : z.comp (Subalgebra.inclusion (wideStageValues_mono hST)) = p)
    (t : H₀ →ₐ[k₀] H₁) (ht : IsWidePVNumericalTransition P U hST t) :
    (widePVActualNumericalEmbedding U z).comp t = widePVActualNumericalEmbedding P p := by
  apply AlgHom.ext
  intro y
  have hComp : ((widePVActualNumericalEmbedding U z).comp t) y =
      widePVActualNumericalEmbedding U z (t y) := AlgHom.comp_apply _ _ _
  exact hComp.trans (widePVNumericalEmbedding_apply_of_markedTransition P U hST p z hp t ht y)

end

end EValuesFactorization
