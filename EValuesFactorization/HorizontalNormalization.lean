import EValuesFactorization.HorizontalPrimes
import EValuesFactorization.LocalizationRamification

/-! Horizontal ramification is exactly ramification over the scalar localization. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The horizontal height-one test on an integral closure is equivalent to
the height-one test after inverting the nonzero scalars. -/
theorem horizontalNormalization_unramified_iff
    {K R A L : Type} [CommRing K] [IsDomain K] [CommRing R] [CommRing A] [Field L]
    [Algebra R A] [Algebra R L] [Algebra A L] [IsScalarTower R A L]
    (f : K →+* R) [IsLocalization (scalarDenominators f) A]
    [Module.Finite R (integralClosure R L)] :
    (∀ Q : PrimeSpectrum (integralClosure R L), Q.asIdeal.height = 1 →
      (Q.asIdeal.comap (algebraMap R (integralClosure R L))).comap f = ⊥ →
      Algebra.IsUnramifiedAt R Q.asIdeal) ↔
    ∀ Q : PrimeSpectrum (integralClosure A L), Q.asIdeal.height = 1 →
      Algebra.IsUnramifiedAt A Q.asIdeal := by
  let D := integralClosure R L
  let M := scalarDenominators f
  let N := Algebra.algebraMapSubmonoid D M
  let T := A ⊗[R] D
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization N T := baseChange_isLocalization M
  let e := IsLocalization.orderIsoOfPrime N T
  let v : T ≃ₐ[A] integralClosure A L := localizedNormalizationEquiv (D := D) (A := A) (L := L) M
  let g : K →+* D := (algebraMap R D).comp f
  have hN : N = scalarDenominators g := Submonoid.map_map _ _ _
  have hd (q : Ideal D) :
      Disjoint (N : Set D) (q : Set D) ↔ (q.comap (algebraMap R D)).comap f = ⊥ := by
    rw [hN, disjoint_scalarDenominators_iff, Ideal.comap_comap]
  have hEmpty {C : Type} [CommRing C] [Algebra A C] :
      heightOneRamificationPrimes A C = ∅ ↔
        ∀ Q : PrimeSpectrum C, Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt A Q.asIdeal := by
    classical
    constructor
    · intro h Q hQ
      by_contra hn
      have hm : Q ∈ heightOneRamificationPrimes A C := ⟨hQ, hn⟩
      rwa [h] at hm
    · intro h
      exact Set.eq_empty_of_forall_not_mem fun Q hQ => hQ.2 (h Q hQ.1)
  have hTransfer : heightOneRamificationPrimes A T = ∅ ↔
      heightOneRamificationPrimes A (integralClosure A L) = ∅ :=
    ⟨heightOneRamificationPrimes_eq_empty_of_equiv v,
      heightOneRamificationPrimes_eq_empty_of_equiv v.symm⟩
  refine Iff.trans ?_ (hEmpty.symm.trans (hTransfer.trans hEmpty))
  constructor
  · intro h Q hQ
    let q := e ⟨Q.asIdeal, Q.isPrime⟩
    have hHeight : q.val.height = 1 := (IsLocalization.height_comap N Q.asIdeal).trans hQ
    have hUnram := h ⟨q.val, q.property.1⟩ hHeight ((hd q.val).mp q.property.2)
    exact (isUnramifiedAt_localization_iff M Q.asIdeal).mpr hUnram
  · intro h q hq hHorizontal
    let q₀ : {I : Ideal D // I.IsPrime ∧ Disjoint (N : Set D) (I : Set D)} :=
      ⟨q.asIdeal, q.isPrime, (hd q.asIdeal).mpr hHorizontal⟩
    let Q := e.symm q₀
    letI : Q.val.IsPrime := Q.property
    have hqQ : Q.val.comap (algebraMap D T) = q.asIdeal :=
      congrArg Subtype.val (e.apply_symm_apply q₀)
    have hHeight : Q.val.height = 1 := by
      rw [← IsLocalization.height_comap N Q.val, hqQ, hq]
    have hUnram := (isUnramifiedAt_localization_iff M Q.val).mp (h ⟨Q.val, Q.property⟩ hHeight)
    have hPrime : PrimeSpectrum.comap (algebraMap D T) ⟨Q.val, Q.property⟩ = q :=
      PrimeSpectrum.ext hqQ
    let hResult (P : PrimeSpectrum D) : Prop := Algebra.IsUnramifiedAt R P.asIdeal
    exact Eq.mp (congrArg hResult hPrime) hUnram

end

end EValuesFactorization
