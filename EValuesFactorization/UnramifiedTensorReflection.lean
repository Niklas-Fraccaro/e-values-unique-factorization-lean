import EValuesFactorization.HeightOneRamificationTransition
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Nilpotent.Basic

/-! Reflection of unramifiedness by a flat local tensor transition. -/

namespace EValuesFactorization

open scoped TensorProduct

/-- In a flat tensor transition, unramifiedness at an upper prime implies
unramifiedness at its contraction. The local map of the coordinate rings
is faithfully flat, so equality of square-zero lifts descends. -/
theorem isUnramifiedAt_of_flat_tensor_unramified
    {R B D S : Type*} [CommRing R] [CommRing B] [CommRing D] [CommRing S]
    [Algebra R B] [Algebra R D] [Algebra R S] [Algebra B S] [IsScalarTower R B S]
    [Module.Flat R B] (e : B ⊗[R] D ≃ₐ[B] S)
    (p : Ideal D) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hpQ : p = Q.comap ((e.toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight))
    (hUnram : Algebra.IsUnramifiedAt B Q) :
    Algebra.IsUnramifiedAt R p := by
  let Dp := Localization.AtPrime p
  let Sq := Localization.AtPrime Q
  let f : D →ₐ[R] S := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  letI : Algebra D S := f.toRingHom.toAlgebra
  letI : Module.Flat D S := flat_of_tensor_transition e
  letI : Q.LiesOver p := ⟨hpQ⟩
  letI : IsLocalHom (algebraMap Dp Sq) :=
    Localization.isLocalHom_localRingHom p Q f.toRingHom hpQ
  letI : Module.FaithfullyFlat Dp Sq := Module.FaithfullyFlat.of_flat_of_isLocalHom
  letI : Algebra.FormallyUnramified B Sq := hUnram
  have hLocal (x : D) : algebraMap Dp Sq (algebraMap D Dp x) = algebraMap S Sq (f x) :=
    Localization.localRingHom_to_map p Q f.toRingHom hpQ x
  change Algebra.FormallyUnramified R Dp
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro T _ _ I hI g₁ g₂ he
  letI : Algebra Dp T := g₁.toRingHom.toAlgebra
  letI : SMulCommClass Dp B Sq := SMulCommClass.of_commMonoid Dp B Sq
  let U := Sq ⊗[Dp] T
  let ιS : Sq →ₐ[B] U := Algebra.TensorProduct.includeLeft
  let ιT : T →+* U := (Algebra.TensorProduct.includeRight (R := Dp) (A := Sq)).toRingHom
  have hιT : Function.Injective ιT := Module.FaithfullyFlat.tensorProduct_mk_injective T
  have hBal (z : Dp) : ιS (algebraMap Dp Sq z) = ιT (g₁ z) :=
    Algebra.TensorProduct.algebraMap_apply' z
  letI : Algebra R U := Algebra.compHom U (algebraMap R B)
  letI : SMul B U := (inferInstance : Algebra B U).toSMul
  letI : IsScalarTower R B U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let iT : T →ₐ[R] U :=
    { __ := ιT
      commutes' r := by
        change ιT (algebraMap R T r) = algebraMap R U r
        rw [← g₁.commutes r, ← hBal, IsScalarTower.algebraMap_apply R D Dp, hLocal,
          f.commutes, ← IsScalarTower.algebraMap_apply R S Sq,
          IsScalarTower.algebraMap_apply R B Sq, ιS.commutes,
          ← IsScalarTower.algebraMap_apply R B U] }
  let jD : D →ₐ[R] Dp := IsScalarTower.toAlgHom R D Dp
  let d₂ : D →ₐ[R] U := iT.comp (g₂.comp jD)
  let jS : S →ₐ[B] Sq := IsScalarTower.toAlgHom B S Sq
  let s₁ : S →ₐ[B] U := ιS.comp jS
  let l₂ : B ⊗[R] D →ₐ[B] U :=
    Algebra.TensorProduct.lift (Algebra.ofId B U) d₂ (fun _ _ => Commute.all _ _)
  let s₂ := l₂.comp e.symm.toAlgHom
  have hs₁ (x : D) : s₁ (f x) = ιT (g₁ (jD x)) := by
    change ιS (algebraMap S Sq (f x)) = _
    rw [← hLocal, hBal]
    rfl
  have hs₂ (x : D) : s₂ (f x) = ιT (g₂ (jD x)) := by
    change l₂ (e.symm (e (1 ⊗ₜ[R] x))) = _
    rw [e.symm_apply_apply]
    change (Algebra.TensorProduct.lift (Algebra.ofId B U) d₂ _)
      ((1 : B) ⊗ₜ[R] x) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let J := I.map ιT
  have hJ : J ^ 2 = ⊥ := by
    change I.map ιT ^ 2 = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hRight (x : D) : Ideal.Quotient.mk J (s₂ (f x)) = Ideal.Quotient.mk J (s₁ (f x)) := by
    rw [hs₂, hs₁]
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← map_sub]
    apply Ideal.mem_map_of_mem
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      (DFunLike.congr_fun he (jD x)).symm
  have hTens : ((Ideal.Quotient.mkₐ B J).comp s₂).comp e.toAlgHom =
      ((Ideal.Quotient.mkₐ B J).comp s₁).comp e.toAlgHom := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AlgHom.ext
      exact hRight
  have hRed (y : S) : Ideal.Quotient.mk J (s₂ y) = Ideal.Quotient.mk J (s₁ y) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    exact DFunLike.congr_fun hTens x
  have hUnits (x : Q.primeCompl) : IsUnit (s₂ x) := by
    have hMem : s₂ x - s₁ x ∈ J := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hRed x)
    have hSq := Ideal.pow_mem_pow hMem 2
    rw [hJ] at hSq
    have hNil : IsNilpotent (s₂ x - s₁ x) := ⟨2, (Submodule.mem_bot _).mp hSq⟩
    have hS₁ : IsUnit (s₁ x) := (IsLocalization.map_units Sq x).map ιS
    simpa only [sub_add_cancel] using hNil.isUnit_add_right_of_commute hS₁ (Commute.all _ _)
  let G₂ : Sq →ₐ[B] U := IsLocalization.liftAlgHom hUnits
  have hG₂ (x : S) : G₂ (algebraMap S Sq x) = s₂ x := IsLocalization.lift_eq _ _
  have hEq : (Ideal.Quotient.mkₐ B J).comp G₂ = (Ideal.Quotient.mkₐ B J).comp ιS := by
    apply AlgHom.coe_ringHom_injective
    change (Ideal.Quotient.mk J).comp G₂.toRingHom =
      (Ideal.Quotient.mk J).comp ιS.toRingHom
    apply (IsLocalization.ringHom_ext (S := Sq) (P := U ⧸ J) Q.primeCompl)
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk J (G₂ (algebraMap S Sq x)) = Ideal.Quotient.mk J (s₁ x)
    rw [hG₂]
    exact hRed x
  have hLift : G₂ = ιS := Algebra.FormallyUnramified.comp_injective J hJ hEq
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext p.primeCompl
  apply RingHom.ext
  intro x
  apply hιT
  change ιT (g₁ (jD x)) = ιT (g₂ (jD x))
  rw [← hs₁, ← hs₂, ← hG₂, hLift]
  rfl

end EValuesFactorization
