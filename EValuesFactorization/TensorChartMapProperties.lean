import EValuesFactorization.LeftTensorFiniteUnramified
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Flat.Basic

/-! Extending the middle factor of the literal big cell is finite and unramified. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k A B X Y : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing X] [CommRing Y]
  [Algebra k A] [Algebra k B] [Algebra k X] [Algebra k Y]

private theorem finiteAndUnramified_congr {A' B' : Type u} [CommRing A'] [CommRing B']
    (e : A' ≃+* A) (f : A →+* B) (g : B ≃+* B') (hF : f.Finite) (hU : f.FormallyUnramified) :
    (g.toRingHom.comp (f.comp e.toRingHom)).Finite ∧ (g.toRingHom.comp (f.comp e.toRingHom)).FormallyUnramified :=
  ⟨RingHom.finite_respectsIso.1 _ g (RingHom.finite_respectsIso.2 _ e hF),
    RingHom.FormallyUnramified.respectsIso.1 _ g (RingHom.FormallyUnramified.respectsIso.2 _ e hU)⟩

set_option maxHeartbeats 1300000 in
/-- The literal tensor map on the right is finite and formally unramified
whenever the original coordinate map is. -/
theorem finiteAndUnramified_rightTensorMap (i : A →ₐ[k] B) (hF : i.toRingHom.Finite)
    (hU : i.toRingHom.FormallyUnramified) :
    let t := Algebra.TensorProduct.map (AlgHom.id k X) i
    t.toRingHom.Finite ∧ t.toRingHom.FormallyUnramified := by
  intro t
  let e := Algebra.TensorProduct.comm k X A
  let g := Algebra.TensorProduct.comm k B X
  let f := Algebra.TensorProduct.map i (AlgHom.id k X)
  have h : t = g.toAlgHom.comp (f.comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext'
    intro x a
    change Algebra.TensorProduct.map (AlgHom.id k X) i (x ⊗ₜ[k] a) = g (f (e (x ⊗ₜ[k] a)))
    rw [show e (x ⊗ₜ[k] a) = a ⊗ₜ[k] x from Algebra.TensorProduct.comm_tmul k x a]
    simp only [f, g, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.comm_tmul]
  rw [h]
  exact finiteAndUnramified_congr e.toRingEquiv f.toRingHom g.toRingEquiv
    (finite_leftTensorMap (X := X) i hF) (formallyUnramified_leftTensorMap (X := X) i hU)

set_option maxHeartbeats 1300000 in
/-- The polynomial factors on either side of the torus leave finiteness
and formal unramifiedness of the literal middle coordinate extension intact. -/
theorem finiteAndUnramified_middleTensorMap (i : A →ₐ[k] B) (hF : i.toRingHom.Finite)
    (hU : i.toRingHom.FormallyUnramified) :
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k X) i) (AlgHom.id k Y)
    t.toRingHom.Finite ∧ t.toRingHom.FormallyUnramified := by
  intro t
  obtain ⟨hf, hu⟩ := finiteAndUnramified_rightTensorMap (X := X) i hF hU
  exact ⟨finite_leftTensorMap (X := Y) (Algebra.TensorProduct.map (AlgHom.id k X) i) hf,
    formallyUnramified_leftTensorMap (X := Y) (Algebra.TensorProduct.map (AlgHom.id k X) i) hu⟩

/-- Extending the torus in an actual principal chart gives a finite formally
unramified map out of the original principal localization. -/
theorem finiteAndUnramified_bigCellExtension {C : Type u} [CommRing C] [Algebra k C]
    (chart : C ≃ₐ[k] ((X ⊗[k] A) ⊗[k] Y)) (i : A →ₐ[k] B)
    (hF : i.toRingHom.Finite) (hU : i.toRingHom.FormallyUnramified) :
    let t := (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k X) i)
      (AlgHom.id k Y)).comp chart.toAlgHom
    t.toRingHom.Finite ∧ t.toRingHom.FormallyUnramified := by
  intro t
  let f := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k X) i) (AlgHom.id k Y)
  obtain ⟨hf, hu⟩ := finiteAndUnramified_middleTensorMap (X := X) (Y := Y) i hF hU
  exact ⟨RingHom.finite_respectsIso.2 f.toRingHom chart.toRingEquiv hf,
    RingHom.FormallyUnramified.respectsIso.2 f.toRingHom chart.toRingEquiv hu⟩

/-- The extended big-cell map remains injective when the middle coordinate
map is injective over a field. -/
theorem injective_middleTensorMap {F A' B' X' Y' : Type*} [Field F]
    [CommRing A'] [CommRing B'] [CommRing X'] [CommRing Y']
    [Algebra F A'] [Algebra F B'] [Algebra F X'] [Algebra F Y']
    (i : A' →ₐ[F] B') (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id F X') i)
      (AlgHom.id F Y')) := by
  have h : Function.Injective (Algebra.TensorProduct.map (AlgHom.id F X') i) :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := F) (M := X')) i.toLinearMap
      Function.injective_id hi
  exact TensorProduct.map_injective_of_flat_flat (Algebra.TensorProduct.map (AlgHom.id F X') i).toLinearMap
    (LinearMap.id (R := F) (M := Y')) h Function.injective_id

end EValuesFactorization
