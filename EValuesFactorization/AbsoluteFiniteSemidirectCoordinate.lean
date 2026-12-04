import EValuesFactorization.AbsoluteDeckPointAction
import EValuesFactorization.CoverStage
import EValuesFactorization.FiniteSemidirectCoordinates
import WideE.GaloisKernelReduction

/-! The regular map removing the additive factor of the absolute group. -/

noncomputable section

open WideE
open scoped Polynomial

namespace EValuesFactorization

variable {k H D C ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing D] [HopfAlgebra k D] [Group C] [Fintype C] [DecidableEq C]
  [Fintype ι] [DecidableEq ι]

local instance absoluteFiniteSemidirectPointGroup : Group (D →ₐ[k] k) := hopfPointGroup

/-- On each cyclic branch the quotient coordinate is the relative adjoint
coordinate multiplied by the regular additive inner multiplier. -/
def absoluteFiniteSemidirectCoordinate (e : ι ≃ C) (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) :
    (C → D) →ₐ[k] (ι → H[X]) :=
  let g := (IsScalarTower.toAlgHom k H H[X]).comp j
  let a := (Polynomial.mapAlgHom (Algebra.ofId k H)).comp d
  Pi.algHom k (fun _ : ι => H[X]) fun i =>
    (hopfPointMul g a).comp (Pi.evalAlgHom k (fun _ : C => D) (e i))

set_option maxHeartbeats 850000 in
theorem absoluteFiniteSemidirectCoordinate_point
    (e : ι ≃ C) (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) (i : ι) (x : k) (p : H →ₐ[k] k) :
    (polynomialDeckPoint i x p).comp (absoluteFiniteSemidirectCoordinate e j d) =
      finiteSemidirectPoint (hopfPointMul (p.comp j) ((Polynomial.aeval x).comp d)) (e i) := by
  let E : H[X] →ₐ[k] k := Polynomial.eval₂AlgHom' p x (fun _ => Commute.all _ _)
  let g := (IsScalarTower.toAlgHom k H H[X]).comp j
  let a := (Polynomial.mapAlgHom (Algebra.ofId k H)).comp d
  have hg : E.comp g = p.comp j := by
    apply AlgHom.ext
    intro z
    exact Polynomial.eval₂_C p.toRingHom x
  have ha : E.comp a = (Polynomial.aeval x).comp d := by
    have h : E.comp (Polynomial.mapAlgHom (Algebra.ofId k H)) = (Polynomial.aeval x : k[X] →ₐ[k] k) := by
      apply AlgHom.coe_ringHom_injective
      apply Polynomial.ringHom_ext
      · intro t
        change ((Polynomial.C t).map (algebraMap k H)).eval₂ p.toRingHom x =
          (Polynomial.aeval x : k[X] →ₐ[k] k) (Polynomial.C t)
        rw [Polynomial.map_C, Polynomial.eval₂_C, Polynomial.aeval_C]
        exact p.commutes t
      · change ((Polynomial.X : k[X]).map (algebraMap k H)).eval₂ p.toRingHom x =
          (Polynomial.aeval x : k[X] →ₐ[k] k) Polynomial.X
        rw [Polynomial.map_X, Polynomial.eval₂_X, Polynomial.aeval_X]
    rw [show a = (Polynomial.mapAlgHom (Algebra.ofId k H)).comp d from rfl, ← AlgHom.comp_assoc, h]
  apply AlgHom.ext
  intro z
  change (E.comp (hopfPointMul g a)) (z (e i)) = _
  rw [hopfPointMul_postcompose, hg, ha]
  rfl

/-- At logarithmic shift zero the map restricts to the original adjoint
inclusion on every cyclic component, which detects injectivity. -/
theorem absoluteFiniteSemidirectCoordinate_injective
    (e : ι ≃ C) (j : D →ₐ[k] H) (d : D →ₐ[k] k[X]) (hj : Function.Injective j)
    (hd : (Polynomial.aeval (0 : k)).comp d = Bialgebra.counitAlgHom k D)
    (hSep : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0) :
    Function.Injective (absoluteFiniteSemidirectCoordinate e j d) := by
  intro a b hab
  funext c
  apply hj
  by_contra h
  obtain ⟨p, hp⟩ := hSep _ (sub_ne_zero.mpr h)
  apply hp
  rw [map_sub, sub_eq_zero]
  let i := e.symm c
  have hEval := congrArg (polynomialDeckPoint i 0 p) hab
  change ((polynomialDeckPoint i 0 p).comp (absoluteFiniteSemidirectCoordinate e j d)) a =
    ((polynomialDeckPoint i 0 p).comp (absoluteFiniteSemidirectCoordinate e j d)) b at hEval
  rw [absoluteFiniteSemidirectCoordinate_point, hd, show e i = c from e.apply_symm_apply c] at hEval
  change finiteSemidirectPoint ((p.comp j) * 1) c a = finiteSemidirectPoint ((p.comp j) * 1) c b at hEval
  rw [mul_one] at hEval
  exact hEval

section GroupQuotient

variable {G : Type*} [CommRing G] [HopfAlgebra k G]

local instance absoluteFiniteSemidirectOriginalPoints : Group (H →ₐ[k] k) := hopfPointGroup
local instance absoluteFiniteSemidirectAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The regular finite semidirect coordinate map is the injective Hopf map
for the quotient which absorbs the additive inner action. -/
theorem exists_absoluteFiniteSemidirectQuotient
    (e : ι ≃ C) (chart : G ≃ₐ[k] (ι → H[X]))
    (φ : C × Multiplicative k →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] (C × Multiplicative k)) ≃* (G →ₐ[k] k))
    (hF : ∀ p c a, F ⟨p, (c, a)⟩ = (polynomialDeckPoint (e.symm c) a.toAdd p).comp chart.toAlgHom)
    (j : D →ₐc[k] H) (hj : Function.Injective j) (d : D →ₐ[k] k[X])
    (m : Multiplicative k →* (D →ₐ[k] k))
    (hm : ∀ a, (Polynomial.aeval a.toAdd).comp d = m a)
    (θ : C →* MulAut (D →ₐ[k] k)) (θc : C → D →ₐ[k] D)
    (hθ : ∀ c p, θ c p = p.comp (θc c))
    (hAct : ∀ c a p, (φ (c, a) p).comp (j : D →ₐ[k] H) =
      m a * θ c (p.comp (j : D →ₐ[k] H)) * (m a)⁻¹)
    (hFixed : ∀ c a, θ c (m a) = m a)
    (hSepH : ∀ z : H, z ≠ 0 → ∃ p : H →ₐ[k] k, p z ≠ 0)
    (hSepG : ∀ z : G, z ≠ 0 → ∃ p : G →ₐ[k] k, p z ≠ 0) :
    let f₀ := (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[k] H) d)).toRingHom
    ∃ I : HopfAlgebra k (C → D),
      I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) ∧
      letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
      letI : HopfAlgebra k (C → D) := I
      ∃ (f : (C → D) →ₐc[k] G) (l : (D →ₐ[k] k) → C → ((C → D) →ₐ[k] k)),
        Function.Injective f ∧ (f : (C → D) →ₐ[k] G).toRingHom = f₀ ∧
        (∀ p c x, l p c x = p (x c)) ∧
        (l (Bialgebra.counitAlgHom k D) 1 = Bialgebra.counitAlgHom k (C → D)) ∧
        (∀ p q c d, hopfPointMul (l p c) (l q d) =
          l (hopfPointMul p (q.comp (θc c))) (c * d)) ∧
        ∀ p c a, (F ⟨p, (c, a)⟩).comp (f : (C → D) →ₐ[k] G) =
          l ((p.comp (j : D →ₐ[k] H)) * m a) c := by
  let π := hopfPointPrecompose (A := k) j
  let q := absoluteAdjointQuotient φ θ π m hAct hFixed
  let r : (G →ₐ[k] k) →* ((D →ₐ[k] k) ⋊[θ] C) := q.comp F.symm.toMonoidHom
  let τ (p : G →ₐ[k] k) := ((r p).left, (r p).right)
  let f := chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[k] H) d)
  have hd : (Polynomial.aeval (0 : k)).comp d = Bialgebra.counitAlgHom k D :=
    (hm 1).trans (map_one m)
  have hf : Function.Injective f := chart.symm.injective.comp
    (absoluteFiniteSemidirectCoordinate_injective e (j : D →ₐ[k] H) d hj hd hSepH)
  have hτ (p : H →ₐ[k] k) (c : C) (a : Multiplicative k) :
      τ (F ⟨p, (c, a)⟩) = ((p.comp (j : D →ₐ[k] H)) * m a, c) := by
    change ((q (F.symm (F ⟨p, (c, a)⟩))).left, (q (F.symm (F ⟨p, (c, a)⟩))).right) = _
    rw [F.symm_apply_apply]
    rfl
  have hEval (p : G →ₐ[k] k) : p.comp f = finiteSemidirectPoint (τ p).1 (τ p).2 := by
    obtain ⟨⟨p, c, a⟩, rfl⟩ := F.surjective p
    rw [hτ, hF]
    have hId : chart.toAlgHom.comp chart.symm.toAlgHom = AlgHom.id k (ι → H[X]) :=
      AlgHom.ext fun x => chart.apply_symm_apply x
    change (polynomialDeckPoint (e.symm c) a.toAdd p).comp (chart.toAlgHom.comp
        (chart.symm.toAlgHom.comp (absoluteFiniteSemidirectCoordinate e (j : D →ₐ[k] H) d))) = _
    rw [← AlgHom.comp_assoc chart.toAlgHom, hId, AlgHom.id_comp, absoluteFiniteSemidirectCoordinate_point,
      hm, e.apply_symm_apply]
    rfl
  have hMul (p q : G →ₐ[k] k) : τ (p * q) =
      (hopfPointMul (τ p).1 ((τ q).1.comp (θc (τ p).2)), (τ p).2 * (τ q).2) := by
    change ((r (p * q)).left, (r (p * q)).right) = _
    rw [map_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, hθ]
    rfl
  have hInv (p : G →ₐ[k] k) : τ p⁻¹ =
      (((τ p).1.comp (hopfAntipodeAlgHom k D)).comp (θc (τ p).2⁻¹), (τ p).2⁻¹) := by
    change ((r p⁻¹).left, (r p⁻¹).right) = _
    rw [map_inv, SemidirectProduct.inv_left, SemidirectProduct.inv_right, hθ]
    rfl
  obtain ⟨hΔ, hS⟩ := finiteSemidirectMaps_compatible θc f τ hSepG hEval hMul hInv
  let I := hopfOfInjective f hf (finiteSemidirectComul θc) (finiteSemidirectAntipode θc).toLinearMap hΔ hS
  have hI : I.toBialgebra.toAlgebra = Pi.algebra C (fun _ => D) := rfl
  letI : Algebra k (C → D) := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k (C → D) := I
  let j' : (C → D) →ₐc[k] G := BialgHom.ofAlgHom f (LinearMap.ext fun _ => rfl) (LinearMap.ext hΔ)
  refine ⟨I, hI, j', finiteSemidirectPoint, hf, rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · have hOne : τ 1 = (1, 1) := by
      change ((r 1).left, (r 1).right) = _
      rw [map_one]
      rfl
    have h := hEval 1
    rw [hOne] at h
    exact h.symm
  · intro p p' c c'
    apply AlgHom.ext
    intro x
    exact finiteSemidirectComul_point θc p p' c c' x
  · intro p c a
    exact (hEval (F ⟨p, (c, a)⟩)).trans
      (congrArg (fun z => finiteSemidirectPoint z.1 z.2) (hτ p c a))

end GroupQuotient

end EValuesFactorization
