import EValuesFactorization.PVTransition
import Mathlib.RingTheory.Bialgebra.Equiv

/-! Compatible differential presentations have the same relative PV constants. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {k Q S T : Type*} [Field k] [CommRing Q] [CommRing S] [CommRing T]
  [Algebra k Q] [Algebra k S] [Algebra k T] [Algebra Q S] [Algebra Q T]
  [IsScalarTower k Q S] [IsScalarTower k Q T]
  (dQ : Derivation k Q Q) (dS : Derivation k S S) (dT : Derivation k T T)
  (hS : ∀ a, dS (algebraMap Q S a) = algebraMap Q S (dQ a))
  (hT : ∀ a, dT (algebraMap Q T a) = algebraMap Q T (dQ a))
  (e : S ≃ₐ[Q] T) (he : ∀ s, dT (e s) = e (dS s))

local notation "H" => pvConstantAlgebra dQ dS hS
local notation "J" => pvConstantAlgebra dQ dT hT

omit [Algebra k Q] [IsScalarTower k Q S] [IsScalarTower k Q T] in
include he in
private theorem inverseDifferential (t : T) : dS (e.symm t) = e.symm (dT t) := by
  apply e.injective
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

/-- An equivariant change of the differential presentation transports the actual constants. -/
def pvConstantAlgEquiv : H ≃ₐ[k] J := by
  let f := pvConstantMap dQ dS dT hS hT e.toAlgHom he
  let g := pvConstantMap dQ dT dS hT hS e.symm.toAlgHom (inverseDifferential dS dT e he)
  let F := Algebra.TensorProduct.congr e e
  apply AlgEquiv.ofAlgHom f g
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    change F (F.symm (x : T ⊗[Q] T)) = (x : T ⊗[Q] T)
    exact F.apply_symm_apply x.val
  · apply AlgHom.ext
    intro x
    apply Subtype.ext
    change F.symm (F (x : S ⊗[Q] S)) = (x : S ⊗[Q] S)
    exact F.symm_apply_apply x.val

@[simp] theorem pvConstantAlgEquiv_coe (x : H) :
    ((pvConstantAlgEquiv dQ dS dT hS hT e he) x : T ⊗[Q] T) =
      Algebra.TensorProduct.congr e e (x : S ⊗[Q] S) := rfl

include he in
/-- The canonical PV multiplication is bijective in either differential presentation. -/
theorem pvConstantMultiplication_bijective_of_algEquiv
    (hm : Function.Bijective (pvConstantMultiplication dQ dT hT)) :
    Function.Bijective (pvConstantMultiplication dQ dS hS) := by
  let F := Algebra.TensorProduct.congr e e
  let G := Algebra.TensorProduct.congr (e.restrictScalars k)
    (pvConstantAlgEquiv dQ dS dT hS hT e he)
  have hcomp : ⇑(pvConstantMultiplication dQ dS hS) =
      F.symm ∘ pvConstantMultiplication dQ dT hT ∘ G := by
    funext z
    apply F.injective
    change F (pvConstantMultiplication dQ dS hS z) =
      F (F.symm (pvConstantMultiplication dQ dT hT (G z)))
    rw [F.apply_symm_apply]
    exact (pvConstantMultiplication_natural dQ dS dT hS hT e.toAlgHom he z).symm
  rw [hcomp]
  exact F.symm.bijective.comp (hm.comp G.bijective)

variable [Nontrivial S] [Nontrivial T]
  (mS : Function.Bijective (pvConstantMultiplication dQ dS hS))
  (mT : Function.Bijective (pvConstantMultiplication dQ dT hT))
  (cS : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)
  (cT : ∀ t, dT t = 0 → ∃ c : k, algebraMap k T c = t)

/-- The differential presentation equivalence respects the Hopf coordinates. -/
def pvConstantBialgEquivOfAlgEquiv :
    letI := pvConstantHopfAlgebra dQ dS hS mS cS
    letI := pvConstantHopfAlgebra dQ dT hT mT cT
    H ≃ₐc[k] J := by
  letI := pvConstantHopfAlgebra dQ dS hS mS cS
  letI := pvConstantHopfAlgebra dQ dT hT mT cT
  let a := pvConstantAlgEquiv dQ dS dT hS hT e he
  let f := pvConstantBialgMap dQ dS dT hS hT e.toAlgHom he mS mT cS cT
  let c : H ≃ₗc[k] J :=
    { a.toLinearEquiv with
      counit_comp := f.counit_comp
      map_comp_comul := f.map_comp_comul }
  exact { c, a.toMulEquiv with }

end

end EValuesFactorization
