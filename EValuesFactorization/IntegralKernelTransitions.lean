import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.KernelTorsorProduct
import WideE.TorsorBaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.FractionRing

/-! Integral kernels preserve primes without a compatible choice of product charts. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped TensorProduct

variable {k B S H : Type*} [Field k] [IsAlgClosed k]
  [CommRing B] [CommRing S] [CommRing H]
  [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
  [HopfAlgebra k H] [IsDomain H]

private theorem affineHopfTorsor_isDomain_of_field
    [Field F] [Algebra k F] [Algebra F S] [IsScalarTower k F S]
    (T : AffineHopfTorsor k F S H) : IsDomain S := by
  letI := T.faithfullyFlat
  letI : Nontrivial S :=
    (Algebra.TensorProduct.lid F S).injective.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := S)
  letI : M.IsMaximal := hM
  let L := S ⧸ M
  letI : Field L := Ideal.Quotient.field M
  let σ : L ⊗[F] S →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) (IsScalarTower.toAlgHom F S L)
      (fun _ _ => Commute.all _ _)
  let e := affineTorsorSectionProduct (T.baseChange (A := L)) σ
  letI : IsDomain (L ⊗[k] H) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (L ⊗[F] S) := Function.Injective.isDomain e.toRingHom e.injective
  let j : S →ₐ[F] L ⊗[F] S := Algebra.TensorProduct.includeRight
  exact Function.Injective.isDomain j.toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap F L).injective)

/-- A torsor under an integral group over the algebraically closed constants
is integral over any integral base. -/
theorem affineHopfTorsor_isDomain_of_integralKernel [IsDomain B]
    (T : AffineHopfTorsor k B S H) : IsDomain S := by
  letI := T.faithfullyFlat
  let F := FractionRing B
  letI : IsDomain (F ⊗[B] S) :=
    affineHopfTorsor_isDomain_of_field (T.baseChange (A := F))
  let j : S →ₐ[B] F ⊗[B] S := Algebra.TensorProduct.includeRight
  exact Function.Injective.isDomain j.toRingHom
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective B F))

/-- The extension of a prime ideal through an integral-kernel torsor remains prime. -/
theorem affineHopfTorsor_isPrime_map_of_integralKernel
    (T : AffineHopfTorsor k B S H) (I : Ideal B) [I.IsPrime] :
    (I.map (algebraMap B S)).IsPrime := by
  letI : IsDomain ((B ⧸ I) ⊗[B] S) :=
    affineHopfTorsor_isDomain_of_integralKernel (T.baseChange (A := B ⧸ I))
  let e : (S ⧸ I.map (algebraMap B S)) ≃+* (B ⧸ I) ⊗[B] S :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toRingEquiv.trans
      (Algebra.TensorProduct.comm B S (B ⧸ I)).toRingEquiv
  let J := I.map (algebraMap B S)
  letI : IsDomain (S ⧸ J) := Function.Injective.isDomain e.toRingHom e.injective
  change J.IsPrime
  rw [← Ideal.mk_ker (I := J)]
  exact RingHom.ker_isPrime (Ideal.Quotient.mk J)

/-- Prime elements persist along an integral-kernel torsor, whether or not
the quotient map has a section over its base. -/
theorem affineHopfTorsor_prime_map_of_integralKernel
    (T : AffineHopfTorsor k B S H) {p : B} (hp : Prime p) :
    Prime (algebraMap B S p) := by
  letI := T.faithfullyFlat
  let I := Ideal.span ({p} : Set B)
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h := affineHopfTorsor_isPrime_map_of_integralKernel T I
  rw [show I = Ideal.span ({p} : Set B) from rfl, Ideal.map_span, Set.image_singleton] at h
  have hne : algebraMap B S p ≠ 0 :=
    fun hz => hp.ne_zero (T.algebraMap_injective (hz.trans (map_zero _).symm))
  exact (Ideal.span_singleton_prime hne).mp h

end

end EValuesFactorization
