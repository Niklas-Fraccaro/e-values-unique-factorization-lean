import EValuesFactorization.EtaleTranslatedCover
import EValuesFactorization.LeftTensorFiniteUnramified

/-! Formal étaleness is preserved by the literal tensor maps of the big cell. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k A B X Y C : Type u} [CommRing k] [CommRing A] [CommRing B]
  [CommRing X] [CommRing Y] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k X] [Algebra k Y] [Algebra k C]

/-- Tensoring a formally étale map in the left factor preserves formal
étaleness for the literal tensor-product coordinate map. -/
theorem formallyEtale_leftTensorMap (i : A →ₐ[k] B) (h : formallyEtaleMap i.toRingHom) :
    formallyEtaleMap (Algebra.TensorProduct.map i (AlgHom.id k X)).toRingHom := by
  letI : Algebra A B := i.toRingHom.toAlgebra
  letI : Algebra.FormallyEtale A B := h
  let f := Algebra.TensorProduct.map i (AlgHom.id k X)
  letI : Algebra (A ⊗[k] X) (B ⊗[k] X) := f.toRingHom.toAlgebra
  exact Algebra.FormallyEtale.of_equiv (leftTensorMapBaseChangeEquiv (X := X) i)

set_option maxHeartbeats 1300000 in
/-- The principal big-cell map is formally étale when the character
coordinate map of the torus is formally étale. -/
theorem formallyEtale_bigCellExtension
    (chart : C ≃ₐ[k] ((X ⊗[k] A) ⊗[k] Y)) (i : A →ₐ[k] B) (h : formallyEtaleMap i.toRingHom) :
    let m := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k X) i) (AlgHom.id k Y)
    formallyEtaleMap (m.comp chart.toAlgHom).toRingHom := by
  intro m
  let e := Algebra.TensorProduct.comm k X A
  let g := Algebra.TensorProduct.comm k B X
  let f := Algebra.TensorProduct.map i (AlgHom.id k X)
  let r := Algebra.TensorProduct.map (AlgHom.id k X) i
  have hr : r = g.toAlgHom.comp (f.comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro x a
    change Algebra.TensorProduct.map (AlgHom.id k X) i (x ⊗ₜ[k] a) = g (f (e (x ⊗ₜ[k] a)))
    simp only [e, f, g, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hr' : formallyEtaleMap r.toRingHom := by
    rw [hr]
    exact formallyEtaleMap_respectsIso.1 (f.toRingHom.comp e.toRingEquiv.toRingHom) g.toRingEquiv
      (formallyEtaleMap_respectsIso.2 f.toRingHom e.toRingEquiv (formallyEtale_leftTensorMap (X := X) i h))
  exact formallyEtaleMap_respectsIso.2 m.toRingHom chart.toRingEquiv (formallyEtale_leftTensorMap (X := Y) r hr')

end EValuesFactorization
