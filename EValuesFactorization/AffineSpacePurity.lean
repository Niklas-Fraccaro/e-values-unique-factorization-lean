import EValuesFactorization.AffineLinePurity
import EValuesFactorization.EtaleAffineSpace

/-! Height-one purity for finite normal covers of affine space. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1300000 in
/-- The finite-normal-domain purity criterion is invariant under a
change of the base by a ring isomorphism. -/
theorem HeightOnePurityForFiniteNormalDomains.of_ringEquiv
    {R S : Type} [CommRing R] [CommRing S]
    (hPurity : HeightOnePurityForFiniteNormalDomains R) (e : R ≃+* S) :
    HeightOnePurityForFiniteNormalDomains S := by
  intro D _ _ _ _ _ hInject hUnram
  letI : Algebra R S := e.toRingHom.toAlgebra
  letI : Algebra R D := ((algebraMap S D).comp e.toRingHom).toAlgebra
  letI : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) e.surjective
  letI : Module.Finite R D := Module.Finite.trans S D
  letI : IsLocalization.Away (1 : R) S :=
    IsLocalization.away_of_isUnit_of_bijective S isUnit_one e.bijective
  letI : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers 1)
  have h : heightOneRamificationPrimes R D = ∅ := by
    classical
    apply Set.eq_empty_of_forall_not_mem
    intro Q hQ
    have hS : Algebra.IsUnramifiedAt S Q.asIdeal := by
      by_contra hn
      have hBad : Q ∈ heightOneRamificationPrimes S D := ⟨hQ.1, hn⟩
      rwa [hUnram] at hBad
    letI : Algebra.IsUnramifiedAt S Q.asIdeal := hS
    exact hQ.2 (Algebra.FormallyUnramified.comp R S (Localization.AtPrime Q.asIdeal))
  letI : Algebra.Etale R D := hPurity D (hInject.comp e.injective) h
  let eR : S ≃ₐ[R] R := AlgEquiv.ofRingEquiv (f := e.symm) e.symm_apply_apply
  let u : (S ⊗[R] D) ≃ₐ[R] D :=
    (Algebra.TensorProduct.congr eR (AlgEquiv.refl : D ≃ₐ[R] D)).trans (Algebra.TensorProduct.lid R D)
  let v : (S ⊗[R] D) ≃ₐ[S] D := AlgEquiv.ofRingEquiv (f := u.toRingEquiv) fun s => by
    obtain ⟨r, rfl⟩ := e.surjective s
    change Algebra.TensorProduct.lid R D (e.symm (e r) ⊗ₜ[R] (1 : D)) = algebraMap S D (e r)
    rw [e.symm_apply_apply, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, mul_one]
    rfl
  exact Algebra.Etale.of_equiv v

private theorem heightOnePurity_field (K : Type) [Field K] [CharZero K] :
    HeightOnePurityForFiniteNormalDomains K := by
  intro D _ _ _ _ _ _ _
  letI : Algebra.IsIntegral K D := Algebra.IsIntegral.of_finite K D
  letI : Field D := (isField_of_isIntegral_of_isField' (Field.toIsField K)).toField
  letI : Algebra.IsSeparable K D := Algebra.IsSeparable.of_integral _ _
  letI : Algebra.FormallyEtale K D := Algebra.FormallyEtale.of_isSeparable K D
  letI : Algebra.FinitePresentation K D := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

set_option maxHeartbeats 1700000 in
/-- Purity for finite normal domain extensions is preserved by adding
finitely many polynomial coordinates to a countable algebra. -/
theorem HeightOnePurityForFiniteNormalDomains.mvPolynomial
    {K R : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Algebra K R] [Countable R]
    (hPurity : HeightOnePurityForFiniteNormalDomains R) (ι : Type) [Finite ι] :
    HeightOnePurityForFiniteNormalDomains (MvPolynomial ι R) := by
  letI : Fintype ι := Fintype.ofFinite ι
  have hFin (n : ℕ) : HeightOnePurityForFiniteNormalDomains (MvPolynomial (Fin n) R) := by
    induction n with
    | zero =>
        exact hPurity.of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
    | succ n ih =>
        let A := MvPolynomial (Fin n) R
        letI : Algebra ℚ A := ((algebraMap K A).comp (Rat.castHom K)).toAlgebra
        letI : Countable A := inferInstanceAs (Countable ((Fin n →₀ ℕ) →₀ R))
        letI : Countable (FractionRing A) := countable_fractionRing A
        letI : IsIntegrallyClosed A := isIntegrallyClosed_mvPolynomial_of_infinite_field (k := K)
        exact ih.polynomial.of_ringEquiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv
  exact (hFin (Fintype.card ι)).of_ringEquiv
    (MvPolynomial.renameEquiv R (Fintype.equivFin ι).symm).toRingEquiv

/-- A polynomial ring in finitely many variables over a countable
characteristic-zero field satisfies purity for finite normal covers. -/
theorem heightOnePurity_mvPolynomial_of_countable
    (K ι : Type) [Field K] [CharZero K] [Countable K] [Finite ι] :
    HeightOnePurityForFiniteNormalDomains (MvPolynomial ι K) :=
  (heightOnePurity_field K).mvPolynomial (K := K) ι

end

end EValuesFactorization
