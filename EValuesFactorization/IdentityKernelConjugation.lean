import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.IdentityComponentCharacters
import WideE.AffineGroupQuotient
import WideE.HopfConnectedDomain
import WideE.HopfKernelTorsor

/-! The identity component of an actual group kernel is normal in the ambient group. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  (f : Q →ₐc[k] H)

local notation "J" => H ⧸ hopfKernelIdeal f

local instance : HopfAlgebra k J := (hopfKernelIdeal_isHopf f).quotientHopf

local instance : Algebra.FiniteType k J := Algebra.FiniteType.of_surjective inferInstance
  (Ideal.Quotient.mkₐ k (hopfKernelIdeal f)) (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal f))

local notation "π" => IsHopfIdeal.quotientBialgHom (hopfKernelIdeal_isHopf f)

set_option maxHeartbeats 650000 in
/-- A point over the lower identity factors through the actual kernel. -/
theorem exists_hopfKernelPoint_of_identity {A : Type u} [CommRing A] [Algebra k A]
    (p : H →ₐ[k] A) (hp : hopfPointPrecompose f p = hopfPointOne) :
    ∃ z : J →ₐ[k] A, z.comp (π : H →ₐ[k] J) = p := by
  have hKill : hopfKernelIdeal f ≤ RingHom.ker p.toRingHom := by
    rw [hopfKernelIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    change p (f x) = 0
    have h := AlgHom.congr_fun hp x
    change p (f x) = algebraMap k A (Bialgebra.counitAlgHom k Q x) at h
    rw [show Bialgebra.counitAlgHom k Q x = 0 from hx, map_zero] at h
    exact h
  exact ⟨Ideal.Quotient.liftₐ _ p hKill, Ideal.Quotient.liftₐ_comp _ _ _⟩

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra k A] [Algebra k B] [Algebra k C]

private theorem tensorPoint_left (p : B →ₐ[k] A) (u : C →ₐ[k] A) :
    (tensorPoint p u).comp (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] C) = p :=
  AlgHom.ext fun x => (tensorPoint_tmul p u x 1).trans (by rw [map_one, mul_one])

private theorem tensorPoint_right (p : B →ₐ[k] A) (u : C →ₐ[k] A) :
    (tensorPoint p u).comp (Algebra.TensorProduct.includeRight : C →ₐ[k] B ⊗[k] C) = u :=
  AlgHom.ext fun x => (tensorPoint_tmul p u 1 x).trans (by rw [map_one, one_mul])

private def postcomposeHopfPoint (a : A →ₐ[k] B) :
    letI : Group (H →ₐ[k] A) := hopfPointGroup
    letI : Group (H →ₐ[k] B) := hopfPointGroup
    (H →ₐ[k] A) →* (H →ₐ[k] B) :=
  letI : Group (H →ₐ[k] A) := hopfPointGroup
  letI : Group (H →ₐ[k] B) := hopfPointGroup
  { toFun := (a.comp ·)
    map_one' := hopfPointOne_postcompose a
    map_mul' := hopfPointMul_postcompose a }

set_option maxHeartbeats 1950000 in
/-- Conjugation of a point in the identity component of a normal subgroup
has a point in that same component as its value over any coefficient algebra. -/
theorem exists_conjugate_identityComponentPoint
    {V : Type u} [CommRing V] [HopfAlgebra k V] [Algebra.FiniteType k V] [IsReduced V]
    (q : H →ₐc[k] V) (hq : Surjective q) (G : ComponentHopfPresentation k V)
    (hNormal : ∀ (R : Type u) [CommRing R] [Algebra k R],
      ∀ (p : H →ₐ[k] R) (u : V →ₐ[k] R), ∃ v : V →ₐ[k] R,
        hopfPointMul (hopfPointMul p (u.comp (q : H →ₐ[k] V)))
          (p.comp (hopfAntipodeAlgHom k H)) = v.comp (q : H →ₐ[k] V))
    (p : H →ₐ[k] A) (u : G.IdentityComponent →ₐ[k] A) :
    let i := G.identityQuotient.comp (q : H →ₐ[k] V)
    ∃ v : G.IdentityComponent →ₐ[k] A,
      hopfPointMul (hopfPointMul p (u.comp i)) (p.comp (hopfAntipodeAlgHom k H)) = v.comp i := by
  let I := G.IdentityComponent
  letI : CommRing I := inferInstanceAs (CommRing G.IdentityComponent)
  letI : HopfAlgebra k I := G.identityHopf
  letI : IsDomain I := G.identityComponent_isDomain
  let Z := H ⊗[k] I
  letI : CommRing Z := inferInstanceAs (CommRing (H ⊗[k] I))
  letI : Algebra k Z := inferInstanceAs (Algebra k (H ⊗[k] I))
  letI : IsDomain Z := tensorProduct_isDomain_of_isAlgClosed
  let l : H →ₐ[k] Z := Algebra.TensorProduct.includeLeft
  let r : I →ₐ[k] Z := Algebra.TensorProduct.includeRight
  let i : H →ₐ[k] I := G.identityQuotient.comp (q : H →ₐ[k] V)
  letI : Group (H →ₐ[k] Z) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] A) := hopfPointGroup
  let z := l * (r.comp i) * l⁻¹
  obtain ⟨zJ, hzJ⟩ := hNormal Z l (r.comp G.identityQuotient)
  have hJ : zJ.comp (q : H →ₐ[k] V) = z := hzJ.symm
  let eZ := tensorPoint (Bialgebra.counitAlgHom k H) (Bialgebra.counitAlgHom k I)
  let E := postcomposeHopfPoint (H := H) eZ
  have hL : E l = 1 := tensorPoint_left (Bialgebra.counitAlgHom k H) (Bialgebra.counitAlgHom k I)
  have hR : E (r.comp i) = 1 := by
    change eZ.comp (r.comp i) = Bialgebra.counitAlgHom k H
    rw [← AlgHom.comp_assoc, tensorPoint_right]
    change G.identityCounit.comp (G.identityQuotient.comp (q : H →ₐ[k] V)) = _
    rw [← AlgHom.comp_assoc, G.identityCounit_comp_quotient]
    exact BialgHomClass.counitAlgHom_comp q
  have hε : eZ.comp z = Bialgebra.counitAlgHom k H := by
    change E (l * (r.comp i) * l⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hL, hR, inv_one, mul_one, mul_one]
  have hεJ : eZ.comp zJ = Bialgebra.counitAlgHom k V := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hq x
    change eZ (zJ (q y)) = Bialgebra.counitAlgHom k V (q y)
    rw [show zJ (q y) = z y from AlgHom.congr_fun hJ y,
      show eZ (z y) = Bialgebra.counitAlgHom k H y from AlgHom.congr_fun hε y]
    exact (AlgHom.congr_fun (BialgHomClass.counitAlgHom_comp q) y).symm
  let a := G.idempotent G.identityIndex
  have ha : zJ a = 1 := by
    letI := G.index_finite
    have haI : IsIdempotentElem (zJ a) := (G.complete.idem G.identityIndex).map zJ
    refine (IsIdempotentElem.iff_eq_zero_or_one.mp haI).resolve_left ?_
    intro h
    have he := AlgHom.congr_fun hεJ a
    change eZ (zJ a) = Bialgebra.counitAlgHom k V a at he
    rw [h, map_zero, G.identityIndex_counit] at he
    exact zero_ne_one he
  have hKill : Ideal.span {1 - a} ≤ RingHom.ker zJ.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change zJ (1 - a) = 0
    rw [map_sub, map_one, ha, sub_self]
  let zI : I →ₐ[k] Z := Ideal.Quotient.liftₐ _ zJ hKill
  have hI : zI.comp i = z := hJ
  let F := tensorPoint p u
  let M := postcomposeHopfPoint (H := H) F
  have hMp : M l = p := tensorPoint_left p u
  have hMu : M (r.comp i) = u.comp i := by
    change F.comp (r.comp i) = _
    rw [← AlgHom.comp_assoc, tensorPoint_right]
  refine ⟨F.comp zI, ?_⟩
  change p * (u.comp i) * p⁻¹ = (F.comp zI).comp i
  rw [AlgHom.comp_assoc, hI]
  change _ = M (l * (r.comp i) * l⁻¹)
  rw [map_mul, map_mul, map_inv, hMp, hMu]

set_option maxHeartbeats 1100000 in
/-- The identity component of the actual kernel is stable under every
ambient conjugation, also over coefficient algebras with nilpotents. -/
theorem exists_conjugate_identityKernelPoint (G : ComponentHopfPresentation k J)
    (hf : Injective f) (p : H →ₐ[k] A) (u : G.IdentityComponent →ₐ[k] A) :
    let i := G.identityQuotient.comp (π : H →ₐ[k] J)
    ∃ v : G.IdentityComponent →ₐ[k] A,
      hopfPointMul (hopfPointMul p (u.comp i)) (p.comp (hopfAntipodeAlgHom k H)) = v.comp i := by
  letI : IsReduced J := hopfKernel_isReduced_of_domain f hf (affineGroupQuotient_faithfullyFlat f hf)
  refine exists_conjugate_identityComponentPoint π (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal f))
    G ?_ p u
  intro R _ _ a b
  letI : Group (H →ₐ[k] R) := hopfPointGroup
  letI : Group (Q →ₐ[k] R) := hopfPointGroup
  let c := b.comp (π : H →ₐ[k] J)
  let ψ := hopfPointPrecompose (A := R) f
  have hc : ψ c = 1 := by
    change b.comp (hopfPointPrecompose f (π : H →ₐ[k] J)) = hopfPointOne
    rw [show hopfPointPrecompose f (π : H →ₐ[k] J) = hopfPointOne from hopfKernel_mk_precompose f,
      hopfPointOne_postcompose]
  have hz : ψ (a * c * a⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hc, mul_one, mul_inv_cancel]
  obtain ⟨v, hv⟩ := exists_hopfKernelPoint_of_identity f (a * c * a⁻¹) hz
  exact ⟨v, hv.symm⟩

end

end EValuesFactorization
