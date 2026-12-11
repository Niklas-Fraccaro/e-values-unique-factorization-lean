import EValuesFactorization.FiniteNormalDomainFractionModel
import EValuesFactorization.LocalizationRamification
import EValuesFactorization.TensorNormalizationEtaleCriterion

/-! Passing from purity for integral closures to purity for finite normal algebras. -/

namespace EValuesFactorization

noncomputable section

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- Finite normal domain extensions can be tested using the integral
closures in their fraction fields. -/
theorem heightOnePurityForFiniteNormalDomains_of_normalizations
    (R : Type) [CommRing R] [IsDomain R]
    (h : ∀ (L : Type) [Field L] [Algebra (FractionRing R) L] [FiniteDimensional (FractionRing R) L],
      letI : Algebra R L := ((algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))).toAlgebra
      (∀ Q : PrimeSpectrum (integralClosure R L),
        Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) → Algebra.Etale R (integralClosure R L)) :
    HeightOnePurityForFiniteNormalDomains R := by
  classical
  intro D _ _ _ _ _ hInject hUnram
  let F := FractionRing R
  let L := FractionRing D
  let g : R →+* L := (algebraMap D L).comp (algebraMap R D)
  have hg : Function.Injective g := (IsFractionRing.injective D L).comp hInject
  let f : F →+* L := IsFractionRing.lift hg
  letI : Algebra F L := f.toAlgebra
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq (R := R) (S := D) (A := L) fun r => by
    change f (algebraMap R F r) = g r
    exact IsFractionRing.lift_algebraMap hg r
  letI : Module.Finite F L := finite_fractionField_of_finite_normal_domain (R := R) (D := D)
  letI : Algebra.IsIntegral R D := Algebra.IsIntegral.of_finite R D
  letI : IsIntegralClosure D R L := IsIntegralClosure.of_isIntegrallyClosed D R L
  let e := IsIntegralClosure.equiv R D L (integralClosure R L)
  have hC := heightOneRamificationPrimes_eq_empty_of_equiv e hUnram
  letI : Algebra.Etale R (integralClosure R L) := h L fun Q hQ => by
    by_contra hn
    have hBad : Q ∈ heightOneRamificationPrimes R (integralClosure R L) := ⟨hQ, hn⟩
    rwa [hC] at hBad
  exact Algebra.Etale.of_equiv e.symm

set_option maxHeartbeats 1000000 in
/-- Purity for finite normal domain extensions gives the height-one test
for a finite integral closure in a finite extension of the fraction field. -/
theorem normalization_etale_iff_heightOne_of_heightOnePurity
    {R L : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra (FractionRing R) L] [Algebra R L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] [Module.Finite R (integralClosure R L)]
    (h : HeightOnePurityForFiniteNormalDomains R) :
    Algebra.Etale R (integralClosure R L) ↔ ∀ Q : PrimeSpectrum (integralClosure R L),
      Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal := by
  constructor
  · intro hEtale Q _
    exact isUnramifiedAt_of_etale Q.asIdeal
  · intro hUnram
    letI : IsIntegrallyClosed (integralClosure R L) :=
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
    apply h (integralClosure R L) (normalization_algebraMap_injective (K := FractionRing R))
    apply Set.eq_empty_of_forall_not_mem
    intro Q hQ
    exact hQ.2 (hUnram Q hQ.1)

end

end EValuesFactorization
