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

private theorem algHom_comp_of_surjective_numerical_chart
    {k A B V X : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing V]
    [Algebra k A] [Algebra k B] [Algebra k V]
    (t : A →ₐ[k] B) (f : A →ₐ[k] V) (g : B →ₐ[k] V) (a : X → A) (b : X → B)
    (ha : Surjective a) (ht : ∀ x, b x = t (a x))
    (hg : ∀ x, g (b x) = f (a x)) : g.comp t = f := by
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := ha y
  exact (congrArg g (ht x).symm).trans (hg x)

variable {d e : ℕ} {F : BroadArithmeticFrame (Fin d)} {G : BroadArithmeticFrame (Fin e)}
  (P : RamifiedFundamental F 0) (U : RamifiedFundamental G 0)

local notation "S" => wideFrobeniusAlgebra F
local notation "T" => wideFrobeniusAlgebra G
local notation "D₀" => wideStageValues S
local notation "D₁" => wideStageValues T
local notation "H₀" => widePVGroup P
local notation "H₁" => widePVGroup U

/-- The proper-quotient realization's marked numerical transition
commutes with the literal complex embeddings at both original indices. -/
theorem widePVNumericalEmbedding_comp_of_markedTransition
    (hST : S ≤ T) (p : D₀ →ₐ[k₀] k₀) (z : D₁ →ₐ[k₀] k₀)
    (hp : z.comp (Subalgebra.inclusion (wideStageValues_mono hST)) = p)
    (t : H₀ →ₐ[k₀] H₁) (ht : IsWidePVNumericalTransition P U hST t) :
    (widePVActualNumericalEmbedding U z).comp t = widePVActualNumericalEmbedding P p := by
  let a : D₀ ≃ₐ[k₀] H₀ := widePVActualNumericalChart P p
  let b : D₁ ≃ₐ[k₀] H₁ := widePVActualNumericalChart U z
  let i : D₀ →ₐ[k₀] D₁ := Subalgebra.inclusion (wideStageValues_mono hST)
  let f : H₀ →ₐ[k₀] ℂ := widePVActualNumericalEmbedding P p
  let g : H₁ →ₐ[k₀] ℂ := widePVActualNumericalEmbedding U z
  have hg (x : D₀) : g (b (i x)) = f (a x) :=
    (widePVActualNumericalEmbedding_chart U z (i x)).trans
      (widePVActualNumericalEmbedding_chart P p x).symm
  exact @algHom_comp_of_surjective_numerical_chart k₀ H₀ H₁ ℂ D₀ _ _ _ _ _ _ _
    t f g a (fun x => b (i x)) a.surjective (ht p z hp) hg

end

end EValuesFactorization
