import EValuesFactorization.EtaleResidueFibers
import EValuesFactorization.EtaleTraceDiscriminant
import EValuesFactorization.HeightOneFiniteExtension
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.BaseChange

/-! Purity in codimension one for finite free normalizations over factorial rings. -/

namespace EValuesFactorization

open scoped TensorProduct nonZeroDivisors

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- A finite free normalization over a noetherian factorial domain is étale
when it is unramified at its height-one primes. -/
theorem finiteStageHeightOnePurity_of_free_integralClosure
    {R K L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Module.Free R (integralClosure R L)] : FiniteStageHeightOnePurity R (integralClosure R L) := by
  classical
  let D := integralClosure R L
  letI : IsIntegrallyClosed R := inferInstance
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  letI : Algebra.FinitePresentation R D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : IsLocalization (Algebra.algebraMapSubmonoid D R⁰) L := IsIntegralClosure.isLocalization R K L D
  letI : Algebra.IsPushout R K D L := (Algebra.isPushout_of_isLocalization R⁰ K D L).symm
  let e : K ⊗[R] D ≃ₐ[K] L := Algebra.IsPushout.equiv R K D L
  let ι := Module.Free.ChooseBasisIndex R D
  letI : Fintype ι := Fintype.ofFinite ι
  let b : Basis ι R D := Module.Free.chooseBasis R D
  intro h
  apply etale_of_separable_genericFiber_of_heightOneEtaleFibers b e
  intro p _ hp
  apply etale_residueFiber_of_isUnramifiedAt_over p
  intro q hPrime hOver
  letI : q.IsPrime := hPrime
  letI : q.LiesOver p := hOver
  have hHeight : q.height = 1 := height_one_of_liesOver_integral
    (normalization_algebraMap_injective (K := K)) p q hp
  by_contra hn
  have hm : (⟨q, hPrime⟩ : PrimeSpectrum D) ∈ heightOneRamificationPrimes R D := ⟨hHeight, hn⟩
  rw [h] at hm
  exact hm

/-- Over a principal ideal domain, a finite normalization is free. Purity
therefore applies to the generic affine and Laurent lines and to DVRs. -/
theorem finiteStageHeightOnePurity_of_pid_integralClosure
    {R K L : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    FiniteStageHeightOnePurity R (integralClosure R L) := by
  let D := integralClosure R L
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  letI : NoZeroSMulDivisors R D := ⟨fun {a x} h => by
    have h' := congrArg Subtype.val h
    change a • (x : L) = 0 at h'
    rw [Algebra.smul_def] at h'
    exact (mul_eq_zero.mp h').imp
      (fun hz => hinj (hz.trans (map_zero _).symm))
      (fun hz => Subtype.ext hz)⟩
  letI : Module.Free R D := inferInstance
  exact finiteStageHeightOnePurity_of_free_integralClosure (K := K)

end EValuesFactorization
