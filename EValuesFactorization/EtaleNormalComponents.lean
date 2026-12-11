import EValuesFactorization.EtaleIntegralClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Pi

/-! Domain factors of a finite étale algebra over a normal base. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- A finite étale domain over a normal noetherian domain is the integral
closure of the base in its fraction field. -/
theorem finiteEtale_domain_isIntegralClosure_of_fraction
    {R D L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing D] [IsDomain D] [Algebra R D] [Module.Finite R D] [Algebra.Etale R D]
    [Field L] [Algebra D L] [IsFractionRing D L] [Algebra R L] [IsScalarTower R D L] :
    IsIntegralClosure D R L := by
  letI : IsIntegrallyClosed D := finiteEtale_isIntegrallyClosed (R := R)
  refine ⟨IsFractionRing.injective D L, ?_⟩
  intro x
  constructor
  · intro hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := D))
  · rintro ⟨a, rfl⟩
    exact IsIntegral.map_of_comp_eq (RingHom.id R) (algebraMap D L)
      ((algebraMap R L).comp_id.trans (IsScalarTower.algebraMap_eq R D L))
      (Algebra.IsIntegral.isIntegral (R := R) a)

/-- A finite étale domain has an injective scalar map over a noetherian domain. -/
theorem finiteEtale_domain_algebraMap_injective
    {R D : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Module.Finite R D] [Algebra.Etale R D] :
    Function.Injective (algebraMap R D) := by
  let F := FractionRing R
  let W := F ⊗[R] D
  letI : Module.Flat R D := etale_flat_of_isNoetherianRing
  letI : Nontrivial W :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right R F D (IsFractionRing.injective R F)
  letI : Algebra D W := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R D W := Algebra.TensorProduct.right_isScalarTower
  intro a b hab
  apply IsFractionRing.injective R F
  apply (algebraMap F W).injective
  rw [← IsScalarTower.algebraMap_apply R F W, ← IsScalarTower.algebraMap_apply R F W,
    IsScalarTower.algebraMap_apply R D W, IsScalarTower.algebraMap_apply R D W, hab]

set_option maxHeartbeats 1350000 in
set_option synthInstance.maxHeartbeats 135000 in
/-- The factors of a finite étale algebra over a normal noetherian domain
are the integral closures in the field factors of its generic fiber. -/
theorem finiteEtale_exists_domainComponents
    {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Algebra.Etale R S] :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → Type) (rings : ∀ i, CommRing (D i)),
      letI : ∀ i, CommRing (D i) := rings
      ∃ (algebras : ∀ i, Algebra R (D i)),
        letI : ∀ i, Algebra R (D i) := algebras
        (∀ i, IsDomain (D i) ∧ Module.Finite R (D i) ∧ Algebra.Etale R (D i)) ∧
        Nonempty (S ≃ₐ[R] (∀ i, D i)) := by
  classical
  let K := FractionRing R
  let T := K ⊗[R] S
  letI : Algebra.Etale K T := inferInstance
  letI : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  letI : IsArtinianRing T := IsArtinianRing.of_finite K T
  let ι := MaximalSpectrum T
  letI : Fintype ι := (nonempty_fintype ι).some
  let F (i : ι) := T ⧸ i.asIdeal
  letI (i : ι) : Field (F i) := Ideal.Quotient.field i.asIdeal
  let e : T ≃ₐ[R] (∀ i, F i) :=
    { IsArtinianRing.equivPi T with commutes' := fun _ => rfl }
  let D (i : ι) : Type := integralClosure R (F i)
  let j : (∀ i, D i) →+* (∀ i, F i) :=
    Pi.ringHom fun i => (algebraMap (D i) (F i)).comp (Pi.evalRingHom D i)
  letI : Algebra (∀ i, D i) (∀ i, F i) := j.toAlgebra
  letI : IsScalarTower R (∀ i, D i) (∀ i, F i) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegralClosure (∀ i, D i) R (∀ i, F i) := by
    constructor
    · intro a b hab
      funext i
      exact Subtype.ext (congrFun hab i)
    · intro x
      constructor
      · intro hx
        exact ⟨fun i => ⟨x i, hx.map (Pi.evalAlgHom R F i)⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        have hx (i : ι) : IsIntegral R (j x i) := (x i).property
        choose p hMonic hZero using hx
        refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ (fun i _ => hMonic i), ?_⟩
        funext i
        change Polynomial.aeval (j x) (∏ i, p i) i = 0
        rw [Polynomial.aeval_pi_apply₂, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hZero i)
  letI : Algebra S T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R S T := Algebra.TensorProduct.right_isScalarTower
  letI : IsIntegralClosure S R T := finiteEtale_isIntegralClosure_genericFiber
  let g : S ≃ₐ[R] (∀ i, D i) := normalizationEquivOfGenericFiber e
  have hg := Algebra.FormallyEtale.of_equiv g
  refine ⟨ι, inferInstance, D, inferInstance, inferInstance, ?_, ⟨g⟩⟩
  intro i
  let f := (Pi.evalAlgHom R D i).comp g.toAlgHom
  letI : Module.Finite R (D i) :=
    Module.Finite.of_surjective f.toLinearMap ((Function.surjective_eval i).comp g.surjective)
  exact ⟨inferInstance, inferInstance, ⟨(Algebra.FormallyEtale.pi_iff _).mp hg i,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩

end

end EValuesFactorization
