import EValuesFactorization.FiniteNormalDomainFractionModel
import EValuesFactorization.FreeNormalizationPurity
import EValuesFactorization.LocalizationRamification
import EValuesFactorization.TensorNormalizationEtaleCriterion

/-! Purity for finite normal domain algebras over a principal ideal domain. -/

namespace EValuesFactorization

noncomputable section

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 950000 in
/-- Finite normal domain covers of a characteristic-zero principal ideal
domain satisfy the height-one étale criterion. -/
theorem heightOnePurityForFiniteNormalDomains_of_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] :
    HeightOnePurityForFiniteNormalDomains R := by
  intro D _ _ _ _ _ hInject hUnram
  let F := FractionRing R
  let L := FractionRing D
  letI : Algebra R L := ((algebraMap D L).comp (algebraMap R D)).toAlgebra
  letI : IsScalarTower R D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hRL : Function.Injective (algebraMap R L) := (IsFractionRing.injective D L).comp hInject
  let f : F →+* L := IsFractionRing.lift hRL
  letI : Algebra F L := f.toAlgebra
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap hRL a).symm
  letI : Module.Finite F L := finite_fractionField_of_finite_normal_domain (R := R) (D := D)
  letI : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral _ _
  letI : Algebra.IsIntegral R D := Algebra.IsIntegral.of_finite R D
  letI : IsIntegralClosure D R L := IsIntegralClosure.of_isIntegrallyClosed D R L
  let e := IsIntegralClosure.equiv R D L (integralClosure R L)
  letI : Algebra.Etale R (integralClosure R L) := finiteStageHeightOnePurity_of_pid_integralClosure
    (K := F) (heightOneRamificationPrimes_eq_empty_of_equiv e hUnram)
  exact Algebra.Etale.of_equiv e.symm

end

end EValuesFactorization
