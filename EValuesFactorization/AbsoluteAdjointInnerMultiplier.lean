import EValuesFactorization.CoverStage
import WideE.HopfPointGroup
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots

/-! The cyclic action fixes the regular additive multiplier. -/

noncomputable section

namespace EValuesFactorization

open WideE

variable {k D : Type*} [Field k] [Infinite k] [CommRing D] [HopfAlgebra k D]

local instance absoluteAdjointInnerPointGroup : Group (D →ₐ[k] k) := hopfPointGroup

/-- Commutation with the additive inner action yields equality of the
regular multiplier maps, by evaluating the polynomial coordinates. -/
theorem absoluteAdjointMultiplier_fixed_of_commutes
    (t : D →ₐ[k] D) (d : D →ₐ[k] Polynomial k) (θ : MulAut (D →ₐ[k] k))
    (hθ : ∀ p : D →ₐ[k] k, θ p = p.comp t)
    (hCenter : Subgroup.center (D →ₐ[k] k) = ⊥)
    (hComm : ∀ x : k,
      Commute θ (MulAut.conj ((Polynomial.aeval x : Polynomial k →ₐ[k] k).comp d))) :
    d.comp t = d := by
  apply AlgHom.ext
  intro a
  apply Polynomial.funext
  intro x
  let p : D →ₐ[k] k := (Polynomial.aeval x : Polynomial k →ₐ[k] k).comp d
  have hp := fixes_of_commutes_with_inner θ p hCenter (hComm x)
  have hx := AlgHom.congr_fun ((hθ p).symm.trans hp) a
  change (Polynomial.aeval x : Polynomial k →ₐ[k] k) (d (t a)) =
    (Polynomial.aeval x : Polynomial k →ₐ[k] k) (d a)
  exact hx

end EValuesFactorization
