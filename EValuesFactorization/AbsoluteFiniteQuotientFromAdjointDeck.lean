import EValuesFactorization.AbsoluteFiniteSemidirectCoordinate
import EValuesFactorization.DeckPointActionsFromPullback
import EValuesFactorization.GeometricIntegrality

/-! The actual regular adjoint deck pullbacks and additive multiplier give
the finite semidirect quotient on its marked scalar points. -/

noncomputable section

open Function WideE
open scoped Polynomial

namespace EValuesFactorization

variable {k G H D C ι : Type*} [Field k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H] [CommRing D] [HopfAlgebra k D]
  [Group C] [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]

local instance absoluteAdjointDeckOriginalPoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance absoluteAdjointDeckAdjointPoints : Group (D →ₐ[k] k) := hopfPointGroup
local instance absoluteAdjointDeckAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup

omit [Group C] [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι] in
/-- Scalar points separate every element of the literal absolute
polynomial deck chart, including when it has several cyclic branches. -/
theorem scalarPoints_separate_polynomialDeckChart [IsAlgClosed k]
    [IsDomain H] [Algebra.FiniteType k H] (chart : G ≃ₐ[k] (ι → H[X]))
    (z : G) (hz : z ≠ 0) : ∃ p : G →ₐ[k] k, p z ≠ 0 := by
  have h : chart z ≠ 0 := fun h => hz (chart.injective (h.trans chart.map_zero.symm))
  obtain ⟨i, hi⟩ : ∃ i, chart z i ≠ 0 := by
    by_contra! h₀
    exact h (funext h₀)
  letI : Algebra.FiniteType k H[X] := Algebra.FiniteType.trans (S := H) inferInstance inferInstance
  obtain ⟨q, hq⟩ := exists_algHom_ne_zero_of_finiteType (k := k) hi
  exact ⟨q.comp ((Pi.evalAlgHom k (fun _ : ι => H[X]) i).comp chart.toAlgHom), hq⟩

set_option maxHeartbeats 1500000 in
/-- The marked derived adjoint coordinate inclusion, its regular deck
pullbacks, and the polynomial inner multiplier determine the exact
finite semidirect Hopf quotient of the absolute stage. -/
theorem exists_absoluteFiniteQuotient_of_adjointDeck
    (e : ι ≃ C) (chart : G ≃ₐ[k] (ι → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (j : D →ₐc[k] H) (hj : Injective j)
    (B : C × Multiplicative k → D →ₐc[k] D) (hOne : B 1 = BialgHom.id k D)
    (hMul : ∀ a b, B (a * b) = (B b).comp (B a))
    (hB : ∀ c a p, (φ (c, a) p).comp (j : D →ₐ[k] H) =
      (p.comp (j : D →ₐ[k] H)).comp (B (c, a) : D →ₐ[k] D))
    (d : D →ₐ[k] k[X])
    (hd₀ : (Polynomial.aeval (0 : k)).comp d = Bialgebra.counitAlgHom k D)
    (hdMul : ∀ t u : k, hopfPointMul ((Polynomial.aeval t).comp d) ((Polynomial.aeval u).comp d) =
      (Polynomial.aeval (t + u)).comp d)
    (hInner : ∀ a (p : D →ₐ[k] k), p.comp (B (1, a) : D →ₐ[k] D) =
      MulAut.conj ((Polynomial.aeval a.toAdd).comp d) p)
    (hCenter : Subgroup.center (D →ₐ[k] k) = ⊥)
    (hSepH : ∀ z : H, z ≠ 0 → ∃ p : H →ₐ[k] k, p z ≠ 0)
    (hSepG : ∀ z : G, z ≠ 0 → ∃ p : G →ₐ[k] k, p z ≠ 0) :
    let f₀ := (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[k] H) d)).toRingHom
    ∃ (θ : C →* MulAut (D →ₐ[k] k)) (I : HopfAlgebra k (C → D)),
      letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k (C → D) := I
      ∃ (f : (C → D) →ₐc[k] G) (l : (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)),
        (∀ c p, θ c p = p.comp (B (c, 1) : D →ₐ[k] D)) ∧
        Injective f ∧ (f : (C → D) →ₐ[k] G).toRingHom = f₀ ∧
        (∀ p c x, l p c x = p (x c)) ∧
        (l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k (C → D)) ∧
        (∀ p q c c', hopfPointMul (l p c) (l q c') =
          l (hopfPointMul p (q.comp (B (c, 1) : D →ₐ[k] D))) (c * c')) ∧
        ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[k] G) =
          l ((p.comp (j : D →ₐ[k] H)) * ((Polynomial.aeval a.toAdd).comp d)) c := by
  obtain ⟨Θ, hΘ⟩ := exists_hopfDeckPointAction B hOne hMul
  let θ := Θ.comp (MonoidHom.inl C (Multiplicative k))
  let m : Multiplicative k →* (D →ₐ[k] k) :=
    { toFun := fun a => (Polynomial.aeval a.toAdd).comp d
      map_one' := hd₀
      map_mul' := fun a b => (hdMul a.toAdd b.toAdd).symm }
  have hθ (c : C) (p : D →ₐ[k] k) : θ c p = p.comp (B (c, 1) : D →ₐ[k] D) := hΘ (c, 1) p
  have hInner' (a : Multiplicative k) : Θ (1, a) = MulAut.conj (m a) := by
    apply MulEquiv.ext
    intro p
    exact (hΘ (1, a) p).trans (hInner a p)
  have hFixed (c : C) (a : Multiplicative k) : θ c (m a) = m a := by
    apply fixes_of_commutes_with_inner _ _ hCenter
    rw [← hInner']
    change Commute (Θ (c, 1)) (Θ (1, a))
    have h : Commute (c, (1 : Multiplicative k)) ((1 : C), a) := by
      change (c * 1, 1 * a) = (1 * c, a * 1)
      exact Prod.ext ((mul_one c).trans (one_mul c).symm) ((one_mul a).trans (mul_one a).symm)
    exact h.map Θ
  have hAct (c : C) (a : Multiplicative k) (p : H →ₐ[k] k) :
      (φ (c, a) p).comp (j : D →ₐ[k] H) = m a * θ c (p.comp (j : D →ₐ[k] H)) * (m a)⁻¹ := by
    have hProd : ((1 : C), a) * (c, (1 : Multiplicative k)) = (c, a) :=
      Prod.ext (one_mul c) (mul_one a)
    rw [hB, ← hΘ, ← hProd, map_mul, MulAut.mul_apply, hInner']
    rfl
  obtain ⟨I, f, l, hf, hf₀, hl, hlOne, hlMul, hlComp⟩ :=
    exists_absoluteFiniteSemidirectQuotient e chart φ F hF j hj d m
    (fun _ => rfl) θ (fun c => B (c, 1)) hθ hAct hFixed hSepH hSepG
  exact ⟨θ, I, f, l, hθ, hf, hf₀, hl, hlOne, hlMul, hlComp⟩

end EValuesFactorization
