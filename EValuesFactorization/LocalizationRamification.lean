import EValuesFactorization.HeightOneRamificationTransition
import EValuesFactorization.GenericFiberNormalization
import EValuesFactorization.FreeNormalizationPurity
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Integral

/-! Absence of codimension-one ramification is preserved by localization. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- Localizing the target preserves unramifiedness over the original
base at a prime and its contraction. -/
theorem isUnramifiedAt_localizationTarget_iff
    {R D B : Type} [CommRing R] [CommRing D] [CommRing B]
    [Algebra R D] [Algebra R B] [Algebra D B] [IsScalarTower R D B]
    (M : Submonoid D) [IsLocalization M B]
    (Q : Ideal B) [Q.IsPrime] :
    let q := Q.under D
    letI : q.IsPrime := Ideal.IsPrime.comap _
    Algebra.IsUnramifiedAt R Q ↔ Algebra.IsUnramifiedAt R q := by
  let q := Q.under D
  letI : q.IsPrime := Ideal.IsPrime.comap _
  let T := Localization.AtPrime Q
  letI : Algebra D T := ((algebraMap B T).comp (algebraMap D B)).toAlgebra
  letI : IsScalarTower D B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap B T (algebraMap R B r) = algebraMap B T (algebraMap D B (algebraMap R D r))
    rw [IsScalarTower.algebraMap_apply R D B]
  letI : IsLocalization.AtPrime T q := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    M T Q
  let e : Localization.AtPrime q ≃ₐ[R] T :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) T).restrictScalars R
  constructor
  · intro h
    letI : Algebra.FormallyUnramified R T := h
    exact Algebra.FormallyUnramified.of_equiv e.symm
  · intro h
    letI : Algebra.FormallyUnramified R (Localization.AtPrime q) := h
    exact Algebra.FormallyUnramified.of_equiv e

set_option maxHeartbeats 1000000 in
/-- On a prime surviving localization, unramifiedness is equivalent on the
two bases. Both conditions describe the same upper local ring. -/
theorem isUnramifiedAt_localizationSquare_iff
    {R D A B : Type} [CommRing R] [CommRing D] [CommRing A] [CommRing B]
    [Algebra R D] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra D B]
    [IsScalarTower R A B] [IsScalarTower R D B]
    (M : Submonoid R) [IsLocalization M A] [IsLocalization (Algebra.algebraMapSubmonoid D M) B]
    (Q : Ideal B) [Q.IsPrime] :
    let q := Q.under D
    letI : q.IsPrime := Ideal.IsPrime.comap _
    Algebra.IsUnramifiedAt A Q ↔ Algebra.IsUnramifiedAt R q := by
  letI : Algebra.FormallyUnramified R A := Algebra.FormallyUnramified.of_isLocalization M
  let T := Localization.AtPrime Q
  have h : Algebra.IsUnramifiedAt A Q ↔ Algebra.IsUnramifiedAt R Q := by
    constructor
    · intro h
      letI : Algebra.FormallyUnramified A T := h
      exact Algebra.FormallyUnramified.comp R A T
    · intro h
      letI : Algebra.FormallyUnramified R T := h
      exact Algebra.FormallyUnramified.of_comp R A T
  exact h.trans (isUnramifiedAt_localizationTarget_iff (Algebra.algebraMapSubmonoid D M) Q)

/-- Localizing the target preserves absence of ramification at height-one
primes over the original base. -/
theorem heightOneRamificationPrimes_eq_empty_of_localizationTarget
    {R D B : Type} [CommRing R] [CommRing D] [CommRing B]
    [Algebra R D] [Algebra R B] [Algebra D B] [IsScalarTower R D B]
    (M : Submonoid D) [IsLocalization M B] (h : heightOneRamificationPrimes R D = ∅) :
    heightOneRamificationPrimes R B = ∅ := by
  classical
  apply Set.eq_empty_of_forall_not_mem
  intro Q hQ
  let q := Q.asIdeal.under D
  letI : q.IsPrime := Ideal.IsPrime.comap _
  have hq : q.height = 1 := (IsLocalization.height_comap M Q.asIdeal).trans hQ.1
  have hUn : Algebra.IsUnramifiedAt R q := by
    apply Classical.byContradiction
    intro hn
    have hBad : (⟨q, inferInstance⟩ : PrimeSpectrum D) ∈ heightOneRamificationPrimes R D := ⟨hq, hn⟩
    rwa [h] at hBad
  exact hQ.2 ((isUnramifiedAt_localizationTarget_iff M Q.asIdeal).mpr hUn)

/-- Unramifiedness at a prime of the localized tensor algebra is equivalent
to unramifiedness at its contraction. -/
theorem isUnramifiedAt_localization_iff
    {R D A : Type} [CommRing R] [CommRing D] [CommRing A] [Algebra R D] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A]
    (Q : Ideal (A ⊗[R] D)) [Q.IsPrime] :
    letI : Algebra D (A ⊗[R] D) := Algebra.TensorProduct.rightAlgebra
    let q := Q.under D
    letI : q.IsPrime := Ideal.IsPrime.comap _
    Algebra.IsUnramifiedAt A Q ↔ Algebra.IsUnramifiedAt R q := by
  letI : Algebra D (A ⊗[R] D) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R D (A ⊗[R] D) := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid D M) (A ⊗[R] D) := baseChange_isLocalization M
  exact isUnramifiedAt_localizationSquare_iff M Q

set_option maxHeartbeats 1300000 in
/-- Localizing the base keeps a finite algebra unramified at its height-one
primes whenever it was unramified at every height-one prime before localization. -/
theorem heightOneRamificationPrimes_eq_empty_of_localization
    {R D A : Type} [CommRing R] [CommRing D] [CommRing A] [Algebra R D] [Algebra R A]
    (M : Submonoid R) [IsLocalization M A]
    (h : heightOneRamificationPrimes R D = ∅) :
    heightOneRamificationPrimes A (A ⊗[R] D) = ∅ := by
  classical
  let B := A ⊗[R] D
  letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R D B := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (Algebra.algebraMapSubmonoid D M) B := baseChange_isLocalization M
  apply Set.eq_empty_of_forall_not_mem
  intro Q hQ
  let q := Q.asIdeal.under D
  letI : q.IsPrime := Ideal.IsPrime.comap _
  let T := Localization.AtPrime Q.asIdeal
  letI : Algebra D T := ((algebraMap B T).comp (algebraMap D B)).toAlgebra
  letI : IsScalarTower D B T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsLocalization.AtPrime T q := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (Algebra.algebraMapSubmonoid D M) T Q.asIdeal
  have hHeight : q.height = Q.asIdeal.height := WithBot.coe_injective
    ((IsLocalization.AtPrime.ringKrullDim_eq_height q T).symm.trans
      (IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal T))
  letI : Algebra.IsUnramifiedAt R q := Classical.byContradiction fun hn => by
    have hm : (⟨q, inferInstance⟩ : PrimeSpectrum D) ∈ heightOneRamificationPrimes R D :=
      ⟨hHeight.trans hQ.1, hn⟩
    rwa [h] at hm
  exact hQ.2 ((isUnramifiedAt_localization_iff M Q.asIdeal).mpr ‹Algebra.IsUnramifiedAt R q›)

set_option maxHeartbeats 1300000 in
/-- The finite integral closure commutes with localization of its base, as
an algebra in the same ambient field. -/
def localizedNormalizationEquiv
    {R D A L : Type} [CommRing R] [CommRing D] [CommRing A] [Field L]
    [Algebra R D] [Algebra R A] [Algebra R L] [Algebra D L] [Algebra A L]
    [IsScalarTower R D L] [IsScalarTower R A L] [IsIntegralClosure D R L] [Module.Finite R D]
    (M : Submonoid R) [IsLocalization M A] :
    (A ⊗[R] D) ≃ₐ[A] integralClosure A L := by
  let B := A ⊗[R] D
  letI : Algebra D B := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R D B := Algebra.TensorProduct.right_isScalarTower
  let N := Algebra.algebraMapSubmonoid D M
  letI : IsLocalization N B := baseChange_isLocalization M
  let f : B →ₐ[A] L := Algebra.TensorProduct.lift
    (Algebra.ofId A L) (IsScalarTower.toAlgHom R D L) (fun _ _ => Commute.all _ _)
  letI : Algebra B L := f.toRingHom.toAlgebra
  letI : IsScalarTower A B L := IsScalarTower.of_algHom f
  have hf (d : D) : f (algebraMap D B d) = algebraMap D L d := by
    change (algebraMap A L 1) * algebraMap D L d = _
    rw [map_one, one_mul]
  have hInj : Function.Injective f := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq N f.toRingHom).mpr
    intro a b
    change algebraMap D B a = algebraMap D B b ↔ f (algebraMap D B a) = f (algebraMap D B b)
    rw [hf, hf]
    exact ⟨fun h => (hf a).symm.trans ((congrArg f h).trans (hf b)),
      fun h => congrArg (algebraMap D B) (IsIntegralClosure.algebraMap_injective D R L h)⟩
  letI : IsIntegralClosure B A L := by
    refine ⟨hInj, ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
      obtain ⟨d, hd⟩ := (IsIntegralClosure.isIntegral_iff (A := D)).mp hm
      let n : N := ⟨algebraMap R D (m : R), ⟨m, m.property, rfl⟩⟩
      let y := IsLocalization.mk' B d n
      have h := congrArg f (IsLocalization.mk'_spec B d n)
      change f (y * algebraMap D B (n : D)) = f (algebraMap D B d) at h
      rw [map_mul, hf, hf] at h
      have hn : algebraMap R L (m : R) ≠ 0 := by
        rw [IsScalarTower.algebraMap_apply R A L]
        exact ((IsLocalization.map_units A m).map (algebraMap A L)).ne_zero
      change f y * algebraMap D L (algebraMap R D (m : R)) = algebraMap D L d at h
      rw [← IsScalarTower.algebraMap_apply R D L] at h
      have hd' : algebraMap D L d = algebraMap R L (m : R) * x := by
        simpa only [Submonoid.smul_def, Algebra.smul_def] using hd
      have h' := h.trans (hd'.trans (mul_comm _ _))
      exact ⟨y, mul_right_cancel₀ hn h'⟩
    · rintro ⟨y, rfl⟩
      exact IsIntegral.map_of_comp_eq (RingHom.id A) f.toRingHom
        (RingHom.ext fun a => (f.commutes a).symm) (Algebra.IsIntegral.isIntegral (R := A) y)
  exact IsIntegralClosure.equiv A B L (integralClosure A L)

set_option maxHeartbeats 900000 in
/-- Changing the ring model by an algebra isomorphism preserves absence of
ramification in codimension one. -/
theorem heightOneRamificationPrimes_eq_empty_of_equiv
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (h : heightOneRamificationPrimes R A = ∅) :
    heightOneRamificationPrimes R B = ∅ := by
  classical
  apply Set.eq_empty_of_forall_not_mem
  intro Q hQ
  let q := Q.asIdeal.comap e.toRingHom
  letI : q.IsPrime := Ideal.IsPrime.comap _
  have hM : q.primeCompl.map e.toMonoidHom = Q.asIdeal.primeCompl := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      change e (e.symm b) ∉ Q.asIdeal
      rwa [e.apply_symm_apply]
  let v := IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime q) (Localization.AtPrime Q.asIdeal) e hM
  have hq : q.height = Q.asIdeal.height := WithBot.coe_injective
    ((IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)).symm.trans
      ((ringKrullDim_eq_of_ringEquiv v.toRingEquiv).trans
        (IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal (Localization.AtPrime Q.asIdeal))))
  letI : Algebra.IsUnramifiedAt R q := Classical.byContradiction fun hn => by
    have hm : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ heightOneRamificationPrimes R A :=
      ⟨hq.trans hQ.1, hn⟩
    rwa [h] at hm
  exact hQ.2 (Algebra.FormallyUnramified.of_equiv v)

set_option maxHeartbeats 1100000 in
/-- If a localization of the base is a principal ideal domain, a finite
normalization unramified in codimension one becomes étale there. -/
theorem finiteEtale_localizedNormalization_of_pid
    {R A K L : Type} [CommRing R] [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field K] [Field L] [Algebra R A] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [Algebra A L] [Algebra R L] [IsScalarTower A K L] [IsScalarTower R A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Module.Finite R (integralClosure R L)]
    (M : Submonoid R) [IsLocalization M A]
    (h : heightOneRamificationPrimes R (integralClosure R L) = ∅) :
    Algebra.Etale A (A ⊗[R] integralClosure R L) := by
  let e := localizedNormalizationEquiv (D := integralClosure R L) (A := A) (L := L) M
  have h' := heightOneRamificationPrimes_eq_empty_of_equiv e
    (heightOneRamificationPrimes_eq_empty_of_localization M h)
  letI : Algebra.Etale A (integralClosure A L) :=
    finiteStageHeightOnePurity_of_pid_integralClosure (K := K) h'
  exact Algebra.Etale.of_equiv e.symm

end

end EValuesFactorization
