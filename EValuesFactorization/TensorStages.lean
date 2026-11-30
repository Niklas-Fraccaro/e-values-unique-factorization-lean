import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Prime persistence in the tensor product stages of Lemma 10. -/

namespace EValuesFactorization

open scoped TensorProduct

noncomputable section

variable {k A C : Type*} [Field k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]

/-- A domain after extending the left factor to its fraction field was already a domain. -/
theorem tensorProduct_isDomain_of_fractionRing [IsDomain A]
    (h : IsDomain ((FractionRing A) ⊗[k] C)) : IsDomain (A ⊗[k] C) := by
  letI := h
  let f := IsScalarTower.toAlgHom k A (FractionRing A)
  let m := Algebra.TensorProduct.map f (AlgHom.id k C)
  have hm : m.toLinearMap = TensorProduct.map f.toLinearMap (LinearMap.id : C →ₗ[k] C) :=
    TensorProduct.ext' (fun _ _ => rfl)
  refine Function.Injective.isDomain m.toRingHom ?_
  change Function.Injective m.toLinearMap
  rw [hm]
  exact TensorProduct.map_injective_of_flat_flat _ _
    (IsFractionRing.injective A (FractionRing A)) Function.injective_id

/-- Quotienting out an extended ideal replaces the left tensor factor by its quotient. -/
def tensorProduct_quotient_left (I : Ideal A) :
    ((A ⊗[k] C) ⧸ I.map (algebraMap A (A ⊗[k] C))) ≃+* ((A ⧸ I) ⊗[k] C) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A ⊗[k] C) I).toRingEquiv.trans
    ((Algebra.TensorProduct.comm A (A ⊗[k] C) (A ⧸ I)).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k A A (A ⧸ I) C).toRingEquiv)

/-- A prime stays prime when the base change to its quotient's fraction field is a domain. -/
theorem prime_tensorProduct_of_fractionRing_quotient [Nontrivial C] {p : A} (hp : Prime p)
    (h : IsDomain ((FractionRing (A ⧸ Ideal.span ({p} : Set A))) ⊗[k] C)) :
    Prime (algebraMap A (A ⊗[k] C) p) := by
  let I := Ideal.span ({p} : Set A)
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let f := algebraMap A (A ⊗[k] C)
  let J := I.map f
  have hspan : J = Ideal.span ({f p} : Set (A ⊗[k] C)) := by
    rw [show J = (Ideal.span ({p} : Set A)).map f from rfl, Ideal.map_span, Set.image_singleton]
  letI : IsDomain ((A ⧸ I) ⊗[k] C) := tensorProduct_isDomain_of_fractionRing h
  let e : ((A ⊗[k] C) ⧸ J) ≃+* ((A ⧸ I) ⊗[k] C) := tensorProduct_quotient_left I
  letI : IsDomain ((A ⊗[k] C) ⧸ J) := Function.Injective.isDomain e.toRingHom e.injective
  have hprime : J.IsPrime := by
    rw [← Ideal.mk_ker (I := J)]
    exact RingHom.ker_isPrime (Ideal.Quotient.mk J)
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k C).injective
  have hne : f p ≠ 0 := fun hzero => hp.ne_zero (hf (hzero.trans (map_zero f).symm))
  exact (Ideal.span_singleton_prime hne).mp (hspan ▸ hprime)

end

universe u

section

variable {k A C : Type u} [Field k] [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]

/-- Prime elements persist after adjoining a factor that stays integral over field extensions. -/
theorem prime_tensorProduct_of_field_baseChange
    (h : ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (K ⊗[k] C))
    {p : A} (hp : Prime p) : Prime (algebraMap A (A ⊗[k] C) p) := by
  letI : IsDomain (k ⊗[k] C) := h k
  letI : Nontrivial C := (Algebra.TensorProduct.lid k C).injective.nontrivial
  letI : (Ideal.span ({p} : Set A)).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact prime_tensorProduct_of_fractionRing_quotient hp
    (h (FractionRing (A ⧸ Ideal.span ({p} : Set A))))

end

end EValuesFactorization
