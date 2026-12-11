import EValuesFactorization.LocalizationRamification

/-! Testing unramifiedness at all primes over a specified lower prime. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing
open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- The primes of a finite normalization over `p` are exactly the maximal
primes of the normalization of the localization at `p`. The unramifiedness
test is the same at corresponding primes. -/
theorem normalization_unramified_over_iff_localized
    {R L : Type} [CommRing R] [Field L] [Algebra R L]
    [Module.Finite R (integralClosure R L)]
    (p : Ideal R) [p.IsPrime] {A : Type} [CommRing A] [IsLocalRing A]
    [Algebra R A] [IsLocalization.AtPrime A p] [Algebra A L] [IsScalarTower R A L] :
    (∀ (q : Ideal (integralClosure R L)) [q.IsPrime] [q.LiesOver p], Algebra.IsUnramifiedAt R q) ↔
      ∀ (Q : Ideal (integralClosure A L)) [Q.IsMaximal] [Q.LiesOver (maximalIdeal A)],
        Algebra.IsUnramifiedAt A Q := by
  let D := integralClosure R L
  let B := integralClosure A L
  let T := A ⊗[R] D
  let M := p.primeCompl
  let N := Algebra.algebraMapSubmonoid D M
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization N T := baseChange_isLocalization M
  let v : T ≃ₐ[A] B := localizedNormalizationEquiv (D := D) (A := A) (L := L) M
  letI : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let i : D →ₐ[R] B := (v.restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight
  letI : Algebra D B := i.toRingHom.toAlgebra
  letI : IsScalarTower R D B := IsScalarTower.of_algHom i
  let v' : T ≃ₐ[D] B := { v.toRingEquiv with commutes' := fun _ => rfl }
  letI : IsLocalization N B := IsLocalization.isLocalization_of_algEquiv N v'
  letI : Module.Finite A B := Module.Finite.of_surjective v.toLinearEquiv.toLinearMap v.surjective
  let e := IsLocalization.orderIsoOfPrime N B
  have hBase (Q : Ideal B) [Q.IsPrime] :
      (Q.comap (algebraMap D B)).comap (algebraMap R D) =
        (Q.comap (algebraMap A B)).comap (algebraMap R A) := by
    rw [Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R D B,
      ← IsScalarTower.algebraMap_eq R A B]
  have hp : (maximalIdeal A).comap (algebraMap R A) = p :=
    IsLocalization.AtPrime.comap_maximalIdeal A p
  constructor
  · intro h Q _ _
    let q := Q.comap (algebraMap D B)
    letI : q.IsPrime := Ideal.IsPrime.comap _
    have hOver : maximalIdeal A = Q.comap (algebraMap A B) := Ideal.over_def Q (maximalIdeal A)
    letI : q.LiesOver p := ⟨by
      change p = (Q.comap (algebraMap D B)).comap (algebraMap R D)
      rw [hBase, ← hOver, hp]⟩
    exact (isUnramifiedAt_localizationSquare_iff M Q).mpr (h q)
  · intro h q _ _
    have hOver : p = q.comap (algebraMap R D) := Ideal.over_def q p
    have hDisj : Disjoint (N : Set D) (q : Set D) := by
      apply Set.disjoint_left.mpr
      rintro s ⟨a, ha, rfl⟩ hs
      apply ha
      change a ∈ q.comap (algebraMap R D) at hs
      rw [← hOver] at hs
      exact hs
    let q₀ : {I : Ideal D // I.IsPrime ∧ Disjoint (N : Set D) (I : Set D)} :=
      ⟨q, inferInstance, hDisj⟩
    let Q := (e.symm q₀).val
    letI : Q.IsPrime := (e.symm q₀).property
    have hqQ : Q.comap (algebraMap D B) = q := congrArg Subtype.val (e.apply_symm_apply q₀)
    let P := Q.comap (algebraMap A B)
    letI : P.IsPrime := Ideal.IsPrime.comap _
    have hP : P.comap (algebraMap R A) = p := by
      rw [← hBase, hqQ, ← hOver]
    have hMax : P = maximalIdeal A := by
      let a := IsLocalization.orderIsoOfPrime M A
      exact congrArg Subtype.val (a.injective (Subtype.ext (hP.trans hp.symm) :
        a ⟨P, inferInstance⟩ = a ⟨maximalIdeal A, inferInstance⟩))
    letI : Q.LiesOver (maximalIdeal A) := ⟨hMax.symm⟩
    letI : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q
      (hMax.symm ▸ (inferInstance : (maximalIdeal A).IsMaximal))
    have hUnram := (isUnramifiedAt_localizationSquare_iff (D := D) M Q).mp (h Q)
    let hTest (P : PrimeSpectrum D) := Algebra.IsUnramifiedAt R P.asIdeal
    have hEq : PrimeSpectrum.comap (algebraMap D B) ⟨Q, inferInstance⟩ = ⟨q, inferInstance⟩ :=
      PrimeSpectrum.ext hqQ
    exact Eq.mp (congrArg hTest hEq) hUnram

end

end EValuesFactorization
