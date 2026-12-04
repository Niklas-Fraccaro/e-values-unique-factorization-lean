import EValuesFactorization.AbsoluteFiniteSemidirectCoordinate

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Polynomial

universe u

variable {k G H D : Type u} {C : Type*} [Field k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H]
  [CommRing D] [HopfAlgebra k D] [Group C]

local instance absoluteAdjointMarksAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance absoluteAdjointMarksRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance absoluteAdjointMarksQuotientPoints : Group (D →ₐ[k] k) := hopfPointGroup

/-- The chart's coordinate map, with the product ring fixed before choosing
the Hopf algebra of the quotient. -/
def absoluteAdjointDeckRingMap {σ : Type*}
    (e : σ ≃ C) (chart : G ≃ₐ[k] (σ → H[X])) (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) :
    (C → D) →+* G :=
  (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e j d)).toRingHom

/-- Compatibility of the finite semidirect quotient with the original
absolute point chart and with the chosen relative coordinate map. -/
def AbsoluteAdjointDeckMarks
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) (θc : C → D →ₐc[k] D)
    (θ : C →* MulAut (D →ₐ[k] k)) (f₀ : (C → D) →+* G)
    (I : HopfAlgebra k (C → D))
    (f : letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
         letI : HopfAlgebra k (C → D) := I
         (C → D) →ₐc[k] G)
    (l : letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
         (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)) : Prop :=
  letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k (C → D) := I
  (∀ c p, θ c p = p.comp (θc c : D →ₐ[k] D)) ∧
  θc 1 = BialgHom.id k D ∧
  (∀ c c', θc (c * c') = (θc c').comp (θc c)) ∧
  Injective f ∧
  (f : (C → D) →ₐ[k] G).toRingHom = f₀ ∧
  (∀ p c x, l p c x = p (x c)) ∧
  (l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k (C → D)) ∧
  (∀ p q c c', hopfPointMul (l p c) (l q c') =
    l (hopfPointMul p (q.comp (θc c : D →ₐ[k] D))) (c * c')) ∧
  ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[k] G) =
    l ((p.comp j) * ((Polynomial.aeval a.toAdd).comp d)) c

/-- The marked finite semidirect quotient over a prescribed relative map. -/
def AbsoluteAdjointDeckData
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (j : D →ₐ[k] H) (f₀ : (D →ₐ[k] k[X]) → (C → D) →+* G) : Prop :=
  ∃ (d : D →ₐ[k] k[X]) (θc : C → D →ₐc[k] D)
    (θ : C →* MulAut (D →ₐ[k] k)) (I : HopfAlgebra k (C → D)),
    I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) ∧
    letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
    letI : HopfAlgebra k (C → D) := I
    ∃ (f : (C → D) →ₐc[k] G) (l : (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)),
      AbsoluteAdjointDeckMarks φ F j d θc θ (f₀ d) I f l

end

end EValuesFactorization
