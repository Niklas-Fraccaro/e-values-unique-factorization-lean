import Mathlib.GroupTheory.SemidirectProduct

/-! An identified relative point and a deck point give the absolute group law. -/

noncomputable section

namespace EValuesFactorization

open Function SemidirectProduct

variable {G H C A : Type*} [Group G] [Group H] [Group C] [Monoid A]

/-- Restriction to an embedded base gives the group map projecting a point
to its chart's deck parameter. -/
def splitDeckProjection {P Q : Type*}
    (e : H × C ≃ G) (act : G →* Function.End P) (deck : C →* Function.End Q)
    (j : Q → P) (hj : Injective j) (hd : Injective deck)
    (hEval : ∀ p c b, act (e (p, c)) (j b) = j (deck c b)) : G →* C := by
  let r (g : G) := (e.symm g).2
  have hr (g : G) (b : Q) : act g (j b) = j (deck (r g) b) := by
    have h := hEval (e.symm g).1 (e.symm g).2 b
    rw [show e ((e.symm g).1, (e.symm g).2) = g from e.apply_symm_apply g] at h
    exact h
  refine { toFun := r, map_one' := hd ?_, map_mul' := fun g h => hd ?_ }
  · funext b
    apply hj
    rw [← hr, map_one, map_one]
    rfl
  · funext b
    apply hj
    rw [← hr, map_mul, map_mul]
    change act g (act h (j b)) = j (deck (r g) (deck (r h) b))
    rw [hr, hr]

set_option maxHeartbeats 850000 in
/-- The given chart is a semidirect product when point actions multiply by
composition and restriction detects the indicated deck component. -/
theorem exists_semidirectEquiv_of_splitDeckPoints
    (e : H × C ≃ G) (act : G →* A) (rel : H →* A) (deck : C →* A)
    (hAct : Injective act) (hEval : ∀ p c, act (e (p, c)) = rel p * deck c)
    (res : G →* C) (hRes : ∀ p c, res (e (p, c)) = c) :
    ∃ (φ : C →* MulAut H) (E : (H ⋊[φ] C) ≃* G), ∀ p c, E ⟨p, c⟩ = e (p, c) := by
  let l : H →* G :=
    { toFun := fun p => e (p, 1)
      map_one' := hAct (by rw [hEval, map_one, map_one, mul_one, map_one])
      map_mul' := fun p q => hAct (by simp only [hEval, map_mul, map_one, mul_one]) }
  let r : C →* G :=
    { toFun := fun c => e (1, c)
      map_one' := hAct (by rw [hEval, map_one, map_one, one_mul, map_one])
      map_mul' := fun c d => hAct (by simp only [hEval, map_mul, map_one, one_mul]) }
  have hl (p : H) : l p ∈ res.ker := by
    change res (e (p, 1)) = 1
    exact hRes p 1
  let L : H →* res.ker := l.codRestrict res.ker hl
  have hL : Bijective L := by
    constructor
    · intro p q hpq
      exact congrArg Prod.fst (e.injective (congrArg Subtype.val hpq))
    · intro g
      obtain ⟨⟨p, c⟩, h⟩ := e.surjective (g : G)
      have hc : c = 1 := (hRes p c).symm.trans ((congrArg res h).trans (MonoidHom.mem_ker.mp g.property))
      subst c
      exact ⟨p, Subtype.ext h⟩
  let η : H ≃* res.ker := MulEquiv.ofBijective L hL
  let rN : C →* res.ker.normalizer := r.codRestrict _ (fun c => by
    rw [Subgroup.normalizer_eq_top]
    exact Subgroup.mem_top (r c))
  let action : C →* MulAut res.ker := (res.ker.normalizerMonoidHom).comp rN
  let φ : C →* MulAut H := ((MulAut.congr η.symm).toMonoidHom).comp action
  have hConj (c : C) : l.comp (φ c).toMonoidHom = (MulAut.conj (r c)).toMonoidHom.comp l := by
    apply MonoidHom.ext
    intro p
    change (↑(η (η.symm (action c (η p)))) : G) = r c * l p * (r c)⁻¹
    rw [η.apply_symm_apply]
    rfl
  let F : H ⋊[φ] C →* G := SemidirectProduct.lift l r hConj
  have hF (a : H ⋊[φ] C) : F a = e (a.left, a.right) := by
    apply hAct
    change act (l a.left * r a.right) = _
    rw [map_mul, show l a.left = e (a.left, 1) from rfl, show r a.right = e (1, a.right) from rfl]
    simp only [hEval, map_one, mul_one, one_mul]
  have hBij : Bijective F := by
    have h : (F : H ⋊[φ] C → G) = e ∘ (equivProd : H ⋊[φ] C ≃ H × C) := funext hF
    rw [h]
    exact e.bijective.comp equivProd.bijective
  exact ⟨φ, MulEquiv.ofBijective F hBij, fun p c => hF ⟨p, c⟩⟩

end EValuesFactorization
