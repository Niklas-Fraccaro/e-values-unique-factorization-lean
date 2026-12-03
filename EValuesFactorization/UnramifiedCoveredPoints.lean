import EValuesFactorization.UnramifiedChartMapUniqueness
import WideE.HopfPointGroup

/-! The point operations of an unramified cover satisfy the group identities at its identity chart. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k A S A' S' T : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [Algebra k S] [CommRing T] [Algebra k T] [IsDomain T] [IsNoetherianRing T]
  [CommRing A'] [CommRing S'] [Algebra A S] [Algebra A A'] [Algebra S S'] [Algebra A S']
  [Algebra A' S'] [IsScalarTower A A' S'] [IsScalarTower A S S'] [IsScalarTower k A S]
  [Algebra.FormallyUnramified A' S']

local notation "ι₀" => (IsScalarTower.toAlgHom k A S)
local notation "ε₀" => (Bialgebra.counitAlgHom k A)

private theorem tensorPoint_comp_map {B C : Type*} [CommRing B] [CommRing C] [Algebra k B]
    [Algebra k C] (l : S →ₐ[k] T) (r : S →ₐ[k] T) (f : B →ₐ[k] S) (g : C →ₐ[k] S) :
    (tensorPoint l r).comp (Algebra.TensorProduct.map f g) = tensorPoint (l.comp f) (r.comp g) := by
  apply Algebra.TensorProduct.ext'
  intro x y
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]

/-- Restriction to the lower group is injective on the maps with the given
augmentation at the identity of the unramified chart. -/
theorem unramifiedCoveredPoint_injective (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (hd : ε₀ d ≠ 0)
    (e : S →ₐ[k] k) (p : T →ₐ[k] k) (he : e.comp ι₀ = ε₀) :
    Function.Injective fun f : {f : S →ₐ[k] T // p.comp f = e} => f.val.comp ι₀ := by
  intro f g h
  apply Subtype.ext
  apply AlgHom.coe_ringHom_injective
  apply ringHom_eq_of_unramifiedPrincipalChart_of_eval_eq (A' := A') (S' := S') d
    f.val.toRingHom g.val.toRingHom (congrArg AlgHom.toRingHom h) p.toRingHom
    (congrArg AlgHom.toRingHom (f.property.trans g.property.symm))
  change IsUnit ((p.comp f.val) (ι₀ d))
  rw [f.property, show e (ι₀ d) = ε₀ d from AlgHom.congr_fun he d]
  exact isUnit_iff_ne_zero.mpr hd

set_option maxHeartbeats 1300000 in
/-- When regular multiplication and inversion lift the lower operations and
preserve the chosen identity, the maps based at that identity form a group. -/
def unramifiedCoveredPointGroup (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (hd : ε₀ d ≠ 0)
    (e : S →ₐ[k] k) (p : T →ₐ[k] k) (D : S →ₐ[k] S ⊗[k] S) (s : S →ₐ[k] S)
    (he : e.comp ι₀ = ε₀)
    (hD : D.comp ι₀ = (Algebra.TensorProduct.map ι₀ ι₀).comp (Bialgebra.comulAlgHom k A))
    (hs : s.comp ι₀ = AlgHom.comp ι₀ (hopfAntipodeAlgHom k A))
    (heD : (tensorPoint e e).comp D = e) (hes : e.comp s = e) :
    Group {f : S →ₐ[k] T // p.comp f = e} := by
  let X := {f : S →ₐ[k] T // p.comp f = e}
  let r (f : X) := f.val.comp ι₀
  have hr : Function.Injective r := unramifiedCoveredPoint_injective (A' := A') (S' := S') d hd e p he
  let mul (f g : X) : X := ⟨(tensorPoint f.val g.val).comp D, by
    rw [← AlgHom.comp_assoc]
    have h : p.comp (tensorPoint f.val g.val) = tensorPoint (p.comp f.val) (p.comp g.val) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, tensorPoint_tmul, map_mul]
    rw [h, f.property, g.property, heD]⟩
  let one : X := ⟨(Algebra.ofId k T).comp e, by
    apply AlgHom.ext
    intro a
    exact p.commutes (e a)⟩
  let inv (f : X) : X := ⟨f.val.comp s, by rw [← AlgHom.comp_assoc, f.property, hes]⟩
  letI : Mul X := ⟨mul⟩
  letI : One X := ⟨one⟩
  letI : Inv X := ⟨inv⟩
  letI : Group (A →ₐ[k] T) := hopfPointGroup
  have hm (f g : X) : r (f * g) = r f * r g := by
    change ((tensorPoint f.val g.val).comp D).comp ι₀ = hopfPointMul (r f) (r g)
    rw [AlgHom.comp_assoc, hD, ← AlgHom.comp_assoc, tensorPoint_comp_map]
    rfl
  have hOne : r 1 = 1 := by
    change ((Algebra.ofId k T).comp e).comp ι₀ = hopfPointOne
    rw [AlgHom.comp_assoc, he]
    rfl
  have hInv (f : X) : r f⁻¹ = (r f)⁻¹ := by
    change (f.val.comp s).comp ι₀ = (f.val.comp ι₀).comp (hopfAntipodeAlgHom k A)
    rw [AlgHom.comp_assoc, hs, AlgHom.comp_assoc]
  refine Group.ofLeftAxioms (fun f g h => hr ?_) (fun f => hr ?_) (fun f => hr ?_)
  · simp only [hm, mul_assoc]
  · simp only [hm, hOne, one_mul]
  · simp only [hm, hInv, hOne, inv_mul_cancel]

end EValuesFactorization
