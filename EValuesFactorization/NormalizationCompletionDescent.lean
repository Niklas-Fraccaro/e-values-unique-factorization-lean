import EValuesFactorization.EtaleTraceDiscriminant
import EValuesFactorization.NoetherianSmoothFlat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module

/-! Étaleness of finite algebras descends from a local adic completion. -/

namespace EValuesFactorization

open scoped TensorProduct

set_option maxHeartbeats 1300000 in
/-- For a noetherian local base, étaleness of the finite algebra after
completion implies étaleness before completion. Flatness descends first,
and the residue-field fiber detects whether the trace discriminant is a unit. -/
theorem finiteEtale_of_adicCompletion_etale
    {R D : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing D] [Algebra R D] [Module.Finite R D]
    [IsNoetherianRing (AdicCompletion (IsLocalRing.maximalIdeal R) R)]
    [Algebra.Etale (AdicCompletion (IsLocalRing.maximalIdeal R) R)
      (AdicCompletion (IsLocalRing.maximalIdeal R) R ⊗[R] D)] : Algebra.Etale R D := by
  classical
  let I := IsLocalRing.maximalIdeal R
  let C := AdicCompletion I R
  let k := R ⧸ I
  letI : Field k := Ideal.Quotient.field I
  let eval : C →ₐ[R] k := (Ideal.quotientEquivAlgOfEq R (pow_one I)).toAlgHom.comp (AdicCompletion.evalₐ I 1)
  have hEval (a : R) : eval (algebraMap R C a) = Ideal.Quotient.mk I a := eval.commutes a
  letI : Module.FaithfullyFlat R C := by
    apply (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R C).mpr
    refine ⟨inferInstance, fun J hJ => ?_⟩
    by_contra hn
    have hMap : J.map (algebraMap R C) = ⊤ := by
      rw [Ideal.smul_top_eq_map] at hJ
      exact (Submodule.restrictScalars_eq_top_iff _ _ _).mp hJ
    have hKer : J.map (algebraMap R C) ≤ RingHom.ker eval.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change eval (algebraMap R C a) = 0
      rw [hEval, Ideal.Quotient.eq_zero_iff_mem]
      exact IsLocalRing.le_maximalIdeal hn ha
    rw [hMap] at hKer
    have hOne : eval 1 = 0 := hKer (Submodule.mem_top : (1 : C) ∈ (⊤ : Ideal C))
    exact one_ne_zero ((map_one eval).symm.trans hOne)
  letI : Module.Flat C (C ⊗[R] D) := etale_flat_of_isNoetherianRing
  letI : Module.Flat R D := Module.Flat.of_flat_tensorProduct (R := R) (M := D) C
  letI : Module.Free R D := Module.free_of_flat_of_isLocalRing
  letI : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra C k := eval.toRingHom.toAlgebra
  letI : IsScalarTower R C k := IsScalarTower.of_algebraMap_eq fun a => (hEval a).symm
  let e : (k ⊗[C] (C ⊗[R] D)) ≃ₐ[k] (k ⊗[R] D) := Algebra.TensorProduct.cancelBaseChange R C k k D
  letI : Algebra.Etale k (k ⊗[C] (C ⊗[R] D)) := inferInstance
  letI : Algebra.Etale k (k ⊗[R] D) := Algebra.Etale.of_equiv (R := k) (A := k ⊗[C] (C ⊗[R] D)) e
  let ι := Module.Free.ChooseBasisIndex R D
  letI : Fintype ι := Fintype.ofFinite ι
  let b : Basis ι R D := Module.Free.chooseBasis R D
  apply etale_of_isUnit_discriminant b
  apply IsLocalRing.not_mem_maximalIdeal.mp
  intro hMem
  let bK : Basis ι k (k ⊗[R] D) := b.baseChange k
  have hNZ := algebraDiscriminant_ne_zero_of_etale_field (K := k) (D := k ⊗[R] D) (ι := ι) bK
  apply hNZ
  have hBasis : ⇑bK = fun i => (1 : k) ⊗ₜ[R] b i := funext (Basis.baseChange_apply k b)
  rw [hBasis]
  rw [algebraDiscriminant_baseChange]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hMem

end EValuesFactorization
