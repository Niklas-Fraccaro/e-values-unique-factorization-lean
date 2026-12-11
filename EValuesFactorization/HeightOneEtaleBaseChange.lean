import EValuesFactorization.NormalizationGoingDown
import EValuesFactorization.NormalizationEtaleCriterion

/-! Height-one ramification under finite étale base change. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- Finite étale base change preserves unramifiedness in codimension one.
Finiteness and going-down identify the height of the upper prime with
that of its contraction. -/
theorem heightOneRamificationPrimes_eq_empty_of_finiteEtale_baseChange
    {R A D : Type} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra R D] [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]
    (h : heightOneRamificationPrimes R D = ∅) :
    letI : Algebra A (D ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
    heightOneRamificationPrimes A (D ⊗[R] A) = ∅ := by
  let T := D ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra.Etale D T := inferInstance
  letI : Module.Finite D T := inferInstance
  letI : Algebra.IsIntegral D T := Algebra.IsIntegral.of_finite D T
  letI : Algebra.HasGoingDown D T := Algebra.HasGoingDown.of_flat
  classical
  apply Set.eq_empty_of_forall_not_mem
  intro Q hQ
  let p := Q.asIdeal.under D
  letI : p.IsPrime := Ideal.IsPrime.comap _
  letI : Q.asIdeal.LiesOver p := ⟨rfl⟩
  have hp : p.height = 1 := (height_eq_of_integral_hasGoingDown Q.asIdeal).symm.trans hQ.1
  have hUn : Algebra.IsUnramifiedAt R p := by
    apply Classical.byContradiction
    intro hn
    have hBad : (⟨p, inferInstance⟩ : PrimeSpectrum D) ∈ heightOneRamificationPrimes R D := ⟨hp, hn⟩
    rwa [h] at hBad
  let U := Localization.AtPrime p
  let V := Localization.AtPrime Q.asIdeal
  let j := Localization.localRingHom p Q.asIdeal (algebraMap D T) Ideal.LiesOver.over
  letI : Algebra U V := j.toAlgebra
  letI : IsScalarTower D U V := IsScalarTower.of_algebraMap_eq fun a => by
    change (algebraMap T V) (algebraMap D T a) = j (algebraMap D U a)
    exact (Localization.localRingHom_to_map p Q.asIdeal (algebraMap D T) Ideal.LiesOver.over a).symm
  letI : IsScalarTower R U V := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R D V, IsScalarTower.algebraMap_apply R D U,
      ← IsScalarTower.algebraMap_apply D U V]
  letI : Algebra.FormallyUnramified D V := isUnramifiedAt_of_etale Q.asIdeal
  letI : Algebra.FormallyUnramified U V := Algebra.FormallyUnramified.of_comp D U V
  letI : Algebra.FormallyUnramified R U := hUn
  letI : Algebra.FormallyUnramified R V := Algebra.FormallyUnramified.comp R U V
  exact hQ.2 (Algebra.FormallyUnramified.of_comp R A V)

end

end EValuesFactorization
