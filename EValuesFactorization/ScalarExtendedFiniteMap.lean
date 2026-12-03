import EValuesFactorization.LeftTensorFiniteUnramified
import EValuesFactorization.IntegralExtensionPoints
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.Flat.Basic

/-! A finite algebra map stays finite after extending its scalar field. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

universe u

variable {k J H S : Type u} [Field k] [Field J] [Algebra k J] [CommRing H]
  [Algebra k H] [CommRing S] [Algebra k S]

set_option maxHeartbeats 1300000 in
/-- The literal left coefficient extension of a finite map is finite
over the scalar extension of its source. -/
theorem finite_scalarExtendedMap (i : H →ₐ[k] S) (hi : i.toRingHom.Finite) :
    (Algebra.TensorProduct.map (AlgHom.id J J) i).toRingHom.Finite := by
  let f := Algebra.TensorProduct.map i (AlgHom.id k J)
  let e := Algebra.TensorProduct.comm k J H
  let g := Algebra.TensorProduct.comm k S J
  let t := Algebra.TensorProduct.map (AlgHom.id J J) i
  have h : t.toRingHom = g.toRingHom.comp (f.toRingHom.comp e.toRingHom) := by
    change (t.restrictScalars k).toRingHom = (g.toAlgHom.comp (f.comp e.toAlgHom)).toRingHom
    congr 1
    apply Algebra.TensorProduct.ext'
    intro a x
    change t (a ⊗ₜ[k] x) = g (f (e (a ⊗ₜ[k] x)))
    simp only [t, e, f, g, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [h]
  have hf : f.toRingHom.Finite := finite_leftTensorMap (X := J) i hi
  exact RingHom.finite_respectsIso.1 (f.toRingHom.comp e.toRingHom) g.toRingEquiv
    (RingHom.finite_respectsIso.2 f.toRingHom e.toRingEquiv hf)

/-- Points over the algebraically closed scalar field lift along the
literal scalar extension of an injective finite coordinate map. -/
theorem exists_scalarExtendedPointLift_of_finite_injective [IsAlgClosed J]
    [Algebra.FiniteType k S] (i : H →ₐ[k] S) (hi : i.toRingHom.Finite) (hInj : Function.Injective i)
    (p : (J ⊗[k] H) →ₐ[J] J) :
    ∃ q : (J ⊗[k] S) →ₐ[J] J, q.comp (Algebra.TensorProduct.map (AlgHom.id J J) i) = p := by
  let t := Algebra.TensorProduct.map (AlgHom.id J J) i
  letI : Algebra.FiniteType J (J ⊗[k] S) := Algebra.FiniteType.baseChange (R := k) J
  have hInj' : Function.Injective t := by
    change Function.Injective (Algebra.TensorProduct.map (AlgHom.id k J) i)
    exact TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := J)) i.toLinearMap
      Function.injective_id hInj
  letI : Algebra (J ⊗[k] H) (J ⊗[k] S) := t.toRingHom.toAlgebra
  letI : Module.Finite (J ⊗[k] H) (J ⊗[k] S) := finite_scalarExtendedMap (J := J) i hi
  exact exists_kPoint_lift_of_injective_integral t hInj' inferInstance p

end EValuesFactorization
