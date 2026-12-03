import EValuesFactorization.FiniteFlatIdentityComponent
import EValuesFactorization.FiniteHopfCoverConstantUnits
import EValuesFactorization.FiniteHopfCoverUnitDescent
import EValuesFactorization.RelativeHopfTensor
import WideE.HopfCartier

/-! Factorial finite covers over a group with scalar units have a unique connected comparison. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k A B C : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing C] [HopfAlgebra k C] [IsDomain C] [Algebra.FiniteType k C]

private def bialgEquivOfBijective {X Y : Type u} [CommRing X] [HopfAlgebra k X]
    [CommRing Y] [HopfAlgebra k Y] (f : X →ₐc[k] Y) (hf : Bijective f) : X ≃ₐc[k] Y := by
  let e := AlgEquiv.ofBijective (f : X →ₐ[k] Y) hf
  let eC : X ≃ₗc[k] Y := { (f : X →ₗc[k] Y), e.toLinearEquiv with }
  exact { eC, e.toMulEquiv with }

set_option maxHeartbeats 2700000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- A connected factorial finite cover of a group with scalar units dominates
every connected finite cover of that group. The identity component of their
fiber product projects isomorphically to the factorial cover. -/
theorem exists_hopfLift_of_factorialFiniteHopfCover
    [UniqueFactorizationMonoid B]
    (j : A →ₐc[k] B) (g : A →ₐc[k] C) (hj : Injective j) (hg : Injective g)
    (hFinJ : (j : A →ₐ[k] B).toRingHom.Finite) (hFinG : (g : A →ₐ[k] C).toRingHom.Finite)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    ∃ f : C →ₐc[k] B, Injective f ∧ (f : C →ₐ[k] B).toRingHom.Finite ∧ f.comp g = j := by
  letI : Algebra A B := (j : A →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra A C := (g : A →ₐ[k] C).toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algHom (j : A →ₐ[k] B)
  letI : IsScalarTower k A C := IsScalarTower.of_algHom (g : A →ₐ[k] C)
  let P := B ⊗[A] C
  letI : CommRing P := inferInstanceAs (CommRing (B ⊗[A] C))
  letI : Algebra k P := inferInstanceAs (Algebra k (B ⊗[A] C))
  letI : Algebra B P := Algebra.TensorProduct.leftAlgebra
  letI : Algebra C P := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.FiniteType A C := hFinG.finiteType
  letI : Algebra.FiniteType B P := Algebra.FiniteType.baseChange (R := A) B
  have hFlatJ : (j : A →ₐ[k] B).toRingHom.Flat := (affineGroupQuotient_faithfullyFlat j hj).toFlat
  have hFlatG : (g : A →ₐ[k] C).toRingHom.Flat := (affineGroupQuotient_faithfullyFlat g hg).toFlat
  have hLeftFin : (algebraMap B P).Finite := RingHom.finite_isStableUnderBaseChange A C B P hFinG
  have hRightFin : (algebraMap C P).Finite := RingHom.finite_isStableUnderBaseChange A B C P hFinJ
  have hType : Algebra.FiniteType k P := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hLeftFlat : (algebraMap B P).Flat := RingHom.Flat.isStableUnderBaseChange A C B P hFlatG
  have hRightFlat : (algebraMap C P).Flat := RingHom.Flat.isStableUnderBaseChange A B C P hFlatJ
  obtain ⟨I, hAlg, l, r, hL, hR, hSq⟩ := exists_relativeTensorHopf j g
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : Module k P := Algebra.toModule
  letI : HopfAlgebra k P := I
  letI : Algebra.FiniteType k P :=
    Eq.mp (congrArg (fun a : Algebra k P => @Algebra.FiniteType k P _ _ a) hAlg.symm) hType
  letI : IsReduced P := hopfIsReduced_of_charZero k P
  obtain ⟨G⟩ := nonempty_componentHopfPresentation
    (hopfAntipodeAlgHom k P) (hopfAntipodeAlgHom_toLinearMap (k := k) (H := P))
  let D := G.IdentityComponent
  letI : HopfAlgebra k D := G.identityHopf
  letI : Algebra.FiniteType k D := G.identityComponent_finiteType
  letI : IsDomain D := G.identityComponent_isDomain
  let π := identityComponentCharacterProjection G
  let l' : B →ₐc[k] D := π.comp l
  let r' : C →ₐc[k] D := π.comp r
  obtain ⟨hlFin, hl⟩ := finite_injective_identityComponentProjection G l
    (hL.symm ▸ hLeftFin) (hL.symm ▸ hLeftFlat)
  obtain ⟨hrFin, hr⟩ := finite_injective_identityComponentProjection G r
    (hR.symm ▸ hRightFin) (hR.symm ▸ hRightFlat)
  have hUnitD := constantUnits_of_finiteHopfCover (l'.comp j) (hl.comp hj) (hlFin.comp hFinJ) hUnits
  let eL := bialgEquivOfBijective l' ⟨hl, surjective_finiteHopfCover_of_constantUnits l' hl hlFin hUnitD⟩
  let f := eL.symm.toBialgHom.comp r'
  have heFin : (eL.symm.toAlgEquiv.toAlgHom.toRingHom).Finite :=
    RingHom.Finite.of_surjective _ eL.symm.surjective
  refine ⟨f, eL.symm.injective.comp hr, heFin.comp hrFin, BialgHom.ext fun a => ?_⟩
  apply eL.injective
  change eL (eL.symm (r' (g a))) = l' (j a)
  exact (eL.apply_symm_apply (r' (g a))).trans (congrArg π (DFunLike.congr_fun hSq.symm a))

/-- Two connected factorial finite covers of a group with scalar units
are isomorphic over that group. -/
theorem exists_equiv_of_factorialFiniteHopfCovers
    [UniqueFactorizationMonoid B] [UniqueFactorizationMonoid C]
    (j : A →ₐc[k] B) (g : A →ₐc[k] C) (hj : Injective j) (hg : Injective g)
    (hFinJ : (j : A →ₐ[k] B).toRingHom.Finite) (hFinG : (g : A →ₐ[k] C).toRingHom.Finite)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    ∃ e : B ≃ₐc[k] C, e.toBialgHom.comp j = g := by
  obtain ⟨f, hf, hFin, h⟩ := exists_hopfLift_of_factorialFiniteHopfCover
    j g hj hg hFinJ hFinG hUnits
  have hUnitsB := constantUnits_of_finiteHopfCover j hj hFinJ hUnits
  let e := bialgEquivOfBijective f ⟨hf, surjective_finiteHopfCover_of_constantUnits f hf hFin hUnitsB⟩
  refine ⟨e.symm, BialgHom.ext fun a => ?_⟩
  apply e.injective
  change e (e.symm (j a)) = f (g a)
  exact (e.apply_symm_apply (j a)).trans (DFunLike.congr_fun h a).symm

end

end EValuesFactorization
