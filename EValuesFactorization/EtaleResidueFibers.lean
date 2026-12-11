import EValuesFactorization.GenericFiberNormalization
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Unramified.Locus

/-! Étaleness of finite fibers from unramifiedness at the primes above them. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

universe u

/-- A finite formally unramified algebra over a field is étale. -/
theorem finiteEtale_of_formallyUnramified_over_field
    {K A : Type u} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
    [Algebra.FormallyUnramified K A] : Algebra.Etale K A := by
  classical
  letI : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  letI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  letI : Fintype (MaximalSpectrum A) := (nonempty_fintype _).some
  let F (i : MaximalSpectrum A) := A ⧸ i.asIdeal
  letI (i : MaximalSpectrum A) : Field (F i) := Ideal.Quotient.field i.asIdeal
  let e : A ≃ₐ[K] (∀ i, F i) := { IsArtinianRing.equivPi A with commutes' := fun _ => rfl }
  apply (Algebra.Etale.iff_exists_algEquiv_prod K A).mpr
  refine ⟨MaximalSpectrum A, inferInstance, F, fun _ => inferInstance, fun _ => inferInstance, e, ?_⟩
  intro i
  letI : Module.Finite K (F i) := Module.Finite.of_surjective ((LinearMap.proj i).comp e.toLinearMap)
    ((Function.surjective_eval i).comp e.surjective)
  letI : Algebra.FormallyUnramified A (F i) := Algebra.FormallyUnramified.quotient i.asIdeal
  letI : Algebra.FormallyUnramified K (F i) := Algebra.FormallyUnramified.comp K A (F i)
  exact ⟨inferInstance, (Algebra.FormallyUnramified.iff_isSeparable K (F i)).mp inferInstance⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A finite algebra has an étale fiber at a prime if it is unramified at
every prime above that prime. -/
theorem etale_residueFiber_of_isUnramifiedAt_over
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime]
    (h : ∀ (q : Ideal S) [q.IsPrime], q.LiesOver p → Algebra.IsUnramifiedAt R q) :
    Algebra.Etale p.ResidueField (p.ResidueField ⊗[R] S) := by
  let A := Localization.AtPrime p
  let B := A ⊗[R] S
  let K := p.ResidueField
  letI : Algebra S B := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R S B := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) B := baseChange_isLocalization p.primeCompl
  letI : Module.Finite A B := inferInstance
  letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hMax (Q : Ideal B) [Q.IsMaximal] : Algebra.IsUnramifiedAt A Q := by
    let q := Q.under S
    letI : q.IsPrime := Ideal.IsPrime.comap _
    have hQA : Q.under A = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q)
    have hq : q.LiesOver p := by
      constructor
      ext r
      change r ∈ p ↔ algebraMap S B (algebraMap R S r) ∈ Q
      rw [← IsScalarTower.algebraMap_apply R S B, IsScalarTower.algebraMap_apply R A B]
      change r ∈ p ↔ algebraMap R A r ∈ Q.under A
      rw [hQA, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.AtPrime.isUnit_to_map_iff A p]
      exact not_not.symm
    letI : Algebra.IsUnramifiedAt R q := h q hq
    let T := Localization.AtPrime Q
    letI : Algebra S T := ((algebraMap B T).comp (algebraMap S B)).toAlgebra
    letI : IsScalarTower S B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => by
      change algebraMap B T (algebraMap R B r) = algebraMap B T (algebraMap S B (algebraMap R S r))
      rw [IsScalarTower.algebraMap_apply R S B]
    letI : IsLocalization.AtPrime T q := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid S p.primeCompl) T Q
    let e : Localization.AtPrime q ≃ₐ[S] T := IsLocalization.algEquiv q.primeCompl _ _
    letI : Algebra.FormallyUnramified R T := Algebra.FormallyUnramified.of_equiv (e.restrictScalars R)
    exact Algebra.FormallyUnramified.of_comp R A T
  letI : Algebra.FormallyUnramified A B := (Algebra.unramifiedLocus_eq_univ_iff).mp (by
    refine Set.eq_univ_of_forall fun Q => ?_
    obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q.asIdeal (show Q.asIdeal.IsPrime from inferInstance).ne_top
    letI : M.IsMaximal := hM
    let Q' : PrimeSpectrum B := ⟨M, inferInstance⟩
    have hsp : Q ⤳ Q' := (PrimeSpectrum.le_iff_specializes Q Q').mp hQM
    exact Algebra.isOpen_unramifiedLocus.stableUnderGeneralization hsp (hMax M))
  letI : Algebra.Etale K (K ⊗[A] B) := finiteEtale_of_formallyUnramified_over_field
  change Algebra.Etale K (K ⊗[R] S)
  let e : (K ⊗[A] B) ≃ₐ[K] (K ⊗[R] S) := Algebra.TensorProduct.cancelBaseChange R A K K S
  exact Algebra.Etale.of_equiv (R := K) (A := K ⊗[A] B) (B := K ⊗[R] S) e

end

end EValuesFactorization
