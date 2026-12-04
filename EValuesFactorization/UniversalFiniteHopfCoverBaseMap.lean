import EValuesFactorization.UniversalFiniteHopfCover
import EValuesFactorization.IntegralDominantMap

/-! Maps between adjoint groups lift to the universal finite covers on the
same coordinate maps. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A B C D : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]
  [CommRing D] [HopfAlgebra k D] [IsDomain D]

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A map from a universal finite cover to the base of another connected
finite cover lifts uniquely. On coordinate rings an injective base
map has an injective lift. -/
theorem IsUniversalFiniteHopfCover.exists_lift_over_baseMap
    {q : C →ₐc[k] D} (h : IsUniversalFiniteHopfCover q)
    (j : A →ₐc[k] B) (hj : Injective j) (hjFin : (j : A →ₐ[k] B).toRingHom.Finite)
    (u : A →ₐc[k] C) :
    ∃ f : B →ₐc[k] D, f.comp j = q.comp u ∧ (Injective u → Injective f) ∧
      ∀ f' : B →ₐc[k] D, f'.comp j = q.comp u → f' = f := by
  letI : Algebra A B := (j : A →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra A C := (u : A →ₐ[k] C).toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom (j : A →ₐ[k] B)
  letI : IsScalarTower k A C := IsScalarTower.of_algHom (u : A →ₐ[k] C)
  let P := C ⊗[A] B
  letI : CommRing P := inferInstanceAs (CommRing (C ⊗[A] B))
  letI : Algebra k P := inferInstanceAs (Algebra k (C ⊗[A] B))
  letI : Algebra C P := Algebra.TensorProduct.leftAlgebra
  letI : Algebra B P :=
    (Algebra.TensorProduct.includeRight : B →ₐ[A] P).toRingHom.toAlgebra
  letI : Algebra.FiniteType A B := hjFin.finiteType
  letI : Algebra.FiniteType C P := Algebra.FiniteType.baseChange (R := A) C
  have hType : Algebra.FiniteType k P := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  have hjFlat : (j : A →ₐ[k] B).toRingHom.Flat :=
    (affineGroupQuotient_faithfullyFlat j hj).toFlat
  have hLeftFin : (algebraMap C P).Finite :=
    RingHom.finite_isStableUnderBaseChange A B C P hjFin
  have hLeftFlat : (algebraMap C P).Flat :=
    RingHom.Flat.isStableUnderBaseChange A B C P hjFlat
  obtain ⟨I, hAlg, l, r, hL, _, hSquare⟩ := exists_relativeTensorHopf u j
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : Module k P := Algebra.toModule
  letI : HopfAlgebra k P := I
  letI : Algebra.FiniteType k P :=
    Eq.mp (congrArg (fun a : Algebra k P => @Algebra.FiniteType k P _ _ a) hAlg.symm) hType
  letI : IsReduced P := hopfIsReduced_of_charZero k P
  obtain ⟨G⟩ := nonempty_componentHopfPresentation
    (hopfAntipodeAlgHom k P) (hopfAntipodeAlgHom_toLinearMap (k := k) (H := P))
  let Q := G.IdentityComponent
  letI : HopfAlgebra k Q := G.identityHopf
  letI : Algebra.FiniteType k Q := G.identityComponent_finiteType
  letI : IsDomain Q := G.identityComponent_isDomain
  let π := identityComponentCharacterProjection G
  let l' : C →ₐc[k] Q := π.comp l
  obtain ⟨hlFin, hl⟩ := finite_injective_identityComponentProjection G l
    (hL.symm ▸ hLeftFin) (hL.symm ▸ hLeftFlat)
  obtain ⟨e, _, _, he, _⟩ := h.2.2 Q l' hl hlFin
  let f := e.comp (π.comp r)
  have hf : f.comp j = q.comp u := by
    apply BialgHom.ext
    intro a
    change e (π (r (j a))) = q (u a)
    exact (congrArg (fun z : P => e (π z)) (DFunLike.congr_fun hSquare.symm a)).trans
      (DFunLike.congr_fun he (u a))
  refine ⟨f, hf, ?_, ?_⟩
  · intro hu
    letI : Module.Finite A B := hjFin
    letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
    refine ringHom_injective_of_integral_of_base_injective (A := A) (S := B) (L := D)
      (f : B →ₐ[k] D).toRingHom ?_
    change Injective (f.comp j)
    rw [hf]
    exact h.1.comp hu
  · intro f' hf'
    letI : Module.Finite k (B ⧸ hopfKernelIdeal j) := coverKernel_finite_of_finite j hjFin
    exact bialgHom_eq_of_comp_eq_of_finiteHopfKernel j f' f (hf'.trans hf.symm)

end

end EValuesFactorization
