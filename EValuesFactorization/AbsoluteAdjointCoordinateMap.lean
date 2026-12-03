import WideE.GaloisInflation
import WideE.HopfPointGroup

/-! The regular coordinate map of the absolute adjoint quotient. -/

noncomputable section

namespace EValuesFactorization

open WideE
open scoped TensorProduct

section Evaluation

variable {k G D C A M Z : Type*} [CommRing k] [CommRing G] [CommRing D]
  [CommRing C] [CommRing A] [CommRing M] [CommRing Z]
  [Algebra k G] [Bialgebra k D] [Algebra k C] [Algebra k A] [Algebra k M] [Algebra k Z]

/-- In the absolute chart the adjoint coordinate is the old adjoint
coordinate multiplied by the additive multiplier. The cyclic coordinate is
the original one. -/
def absoluteAdjointCoordinateMap
    (j : D →ₐ[k] G) (d : D →ₐ[k] A)
    (g : G →ₐ[k] M) (c : C →ₐ[k] M) (a : A →ₐ[k] M) :
    D ⊗[k] C →ₐ[k] M :=
  tensorPoint (hopfPointMul (g.comp j) (a.comp d)) c

/-- Evaluation gives the prescribed quotient formula over every coefficient
algebra. -/
theorem absoluteAdjointCoordinateMap_comp_point
    (j : D →ₐ[k] G) (d : D →ₐ[k] A)
    (g : G →ₐ[k] M) (c : C →ₐ[k] M) (a : A →ₐ[k] M) (p : M →ₐ[k] Z) :
    p.comp (absoluteAdjointCoordinateMap j d g c a) =
      tensorPoint (hopfPointMul ((p.comp g).comp j) ((p.comp a).comp d)) (p.comp c) := by
  let m := hopfPointMul (g.comp j) (a.comp d)
  have hm : p.comp m = hopfPointMul ((p.comp g).comp j) ((p.comp a).comp d) := by
    change p.comp (hopfPointMul (g.comp j) (a.comp d)) = _
    rw [hopfPointMul_postcompose, AlgHom.comp_assoc, AlgHom.comp_assoc]
  apply Algebra.TensorProduct.ext'
  intro x y
  change p (tensorPoint m c (x ⊗ₜ[k] y)) =
    tensorPoint (hopfPointMul ((p.comp g).comp j) ((p.comp a).comp d)) (p.comp c) (x ⊗ₜ[k] y)
  rw [tensorPoint_tmul, tensorPoint_tmul, map_mul, ← hm] <;> rfl

end Evaluation

section IdentityFiber

private theorem hopfPointMul_one_right_aux
    {K H V : Type*} [CommRing K] [CommRing H] [CommRing V]
    [HopfAlgebra K H] [Algebra K V] (f : H →ₐ[K] V) :
    hopfPointMul f hopfPointOne = f := by
  letI : Group (H →ₐ[K] V) := hopfPointGroup
  exact mul_one f

variable {k G D C A : Type*} [CommRing k] [CommRing G] [CommRing D]
  [CommRing C] [CommRing A] [Algebra k G] [HopfAlgebra k D] [Algebra k C] [Algebra k A]

set_option maxHeartbeats 850000 in
/-- On the split absolute product, specializing the additive coordinate to
the identity recovers the original adjoint and cyclic projection. -/
theorem absoluteAdjointCoordinateMap_at_additiveIdentity
    (j : D →ₐ[k] G) (d : D →ₐ[k] A) (ε : A →ₐ[k] k)
    (hd : ε.comp d = Bialgebra.counitAlgHom k D) :
    let M := (G ⊗[k] C) ⊗[k] A
    let p : M →ₐ[k] G ⊗[k] C :=
      tensorPoint (AlgHom.id k (G ⊗[k] C)) ((Algebra.ofId k (G ⊗[k] C)).comp ε)
    let i : G ⊗[k] C →ₐ[k] M := Algebra.TensorProduct.includeLeft
    let g : G →ₐ[k] M := i.comp Algebra.TensorProduct.includeLeft
    let c : C →ₐ[k] M := i.comp Algebra.TensorProduct.includeRight
    let a : A →ₐ[k] M := Algebra.TensorProduct.includeRight
    p.comp (absoluteAdjointCoordinateMap j d g c a) =
      Algebra.TensorProduct.map j (AlgHom.id k C) := by
  intro M p i g c a
  let l : G →ₐ[k] G ⊗[k] C := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[k] G ⊗[k] C := Algebra.TensorProduct.includeRight
  have hi : p.comp i = AlgHom.id k (G ⊗[k] C) := by
    apply AlgHom.ext
    intro x
    change tensorPoint (AlgHom.id k (G ⊗[k] C)) ((Algebra.ofId k (G ⊗[k] C)).comp ε)
      (x ⊗ₜ[k] (1 : A)) = x
    rw [tensorPoint_tmul, map_one, AlgHom.id_apply, mul_one]
  have hg : p.comp g = l := by
    change p.comp (i.comp l) = l
    rw [← AlgHom.comp_assoc, hi, AlgHom.id_comp]
  have hc : p.comp c = r := by
    change p.comp (i.comp r) = r
    rw [← AlgHom.comp_assoc, hi, AlgHom.id_comp]
  have ha : p.comp a = (Algebra.ofId k (G ⊗[k] C)).comp ε := by
    apply AlgHom.ext
    intro x
    change tensorPoint (AlgHom.id k (G ⊗[k] C)) ((Algebra.ofId k (G ⊗[k] C)).comp ε)
      ((1 : G ⊗[k] C) ⊗ₜ[k] x) = _
    rw [tensorPoint_tmul, map_one, one_mul]
  have hda : (p.comp a).comp d =
      (Algebra.ofId k (G ⊗[k] C)).comp (Bialgebra.counitAlgHom k D) := by
    rw [ha, AlgHom.comp_assoc, hd]
  have hgp : (p.comp g).comp j = l.comp j := congrArg (fun f => f.comp j) hg
  have hcomp := absoluteAdjointCoordinateMap_comp_point j d g c a p
  calc
    p.comp (absoluteAdjointCoordinateMap j d g c a) = _ := hcomp
    _ = tensorPoint
        (hopfPointMul (l.comp j)
          ((Algebra.ofId k (G ⊗[k] C)).comp (Bialgebra.counitAlgHom k D))) r :=
      congrArg₂ tensorPoint (congrArg₂ hopfPointMul hgp hda) hc
    _ = _ := ?_
  have hone : hopfPointMul (l.comp j)
      ((Algebra.ofId k (G ⊗[k] C)).comp (Bialgebra.counitAlgHom k D)) = l.comp j :=
    hopfPointMul_one_right_aux (l.comp j)
  rw [hone]
  apply Algebra.TensorProduct.ext'
  intro x y
  rw [tensorPoint_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (j x ⊗ₜ[k] (1 : C)) * ((1 : G) ⊗ₜ[k] y) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end IdentityFiber

end EValuesFactorization
