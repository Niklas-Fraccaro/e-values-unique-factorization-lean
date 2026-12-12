import EValuesFactorization.EtaleAdjoinRoot
import EValuesFactorization.IntegralClosureChart
import EValuesFactorization.NormalAdjoinRootCharts
import Mathlib.RingTheory.Unramified.Locus

/-! Étale charts on a localization of a normalization in a radical extension. -/

namespace EValuesFactorization

noncomputable section

open Polynomial

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

/-- A formally unramified localized chart certifies unramifiedness at every point of the
original normalization where its denominators are invertible. -/
theorem isUnramifiedAt_of_formallyUnramified_localizationChart
    {A R D B : Type} [CommRing A] [CommRing R] [CommRing D] [CommRing B]
    [Algebra A R] [Algebra A D] [Algebra A B] [Algebra R B] [Algebra D B]
    [IsScalarTower A R B] [IsScalarTower A D B] (M : Submonoid A) [IsLocalization M R]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B] [Algebra.FormallyUnramified R B]
    (q : Ideal D) [q.IsPrime] (hq : Algebra.algebraMapSubmonoid D M ≤ q.primeCompl) :
    Algebra.IsUnramifiedAt A q := by
  let N := Algebra.algebraMapSubmonoid D M
  let Q := Localization.AtPrime q
  letI : Algebra B Q := IsLocalization.localizationAlgebraOfSubmonoidLe B Q N q.primeCompl hq
  letI : IsScalarTower D B Q := IsLocalization.localization_isScalarTower_of_submonoid_le B Q N q.primeCompl hq
  letI : IsLocalization (q.primeCompl.map (algebraMap D B)) Q :=
    IsLocalization.isLocalization_of_submonoid_le B Q N q.primeCompl hq
  letI : IsScalarTower A B Q := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A D Q, IsScalarTower.algebraMap_apply D B Q,
      ← IsScalarTower.algebraMap_apply A D B]
  letI : Algebra.FormallyUnramified A R := Algebra.FormallyUnramified.of_isLocalization M
  letI : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.comp A R B
  letI : Algebra.FormallyUnramified B Q :=
    Algebra.FormallyUnramified.of_isLocalization (q.primeCompl.map (algebraMap D B))
  exact Algebra.FormallyUnramified.comp A B Q

/-- An étale localized chart also certifies unramifiedness. -/
theorem isUnramifiedAt_of_etale_localizationChart
    {A R D B : Type} [CommRing A] [CommRing R] [CommRing D] [CommRing B]
    [Algebra A R] [Algebra A D] [Algebra A B] [Algebra R B] [Algebra D B]
    [IsScalarTower A R B] [IsScalarTower A D B] (M : Submonoid A) [IsLocalization M R]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B] [Algebra.Etale R B]
    (q : Ideal D) [q.IsPrime] (hq : Algebra.algebraMapSubmonoid D M ≤ q.primeCompl) :
    Algebra.IsUnramifiedAt A q :=
  isUnramifiedAt_of_formallyUnramified_localizationChart (R := R) (B := B) M q hq

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 125000 in
/-- On a localized normal base, an irreducible radical of a unit presents the
normalization even if the radical branches on the original base. -/
theorem radical_normalization_localizationChart
    {k A R K : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra A R] [Algebra k R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (M : Submonoid A) [IsLocalization M R] (n : ℕ) (hn : 0 < n) (u : Rˣ)
    [Fact (Irreducible ((X ^ n - C (u : R)).map (algebraMap R K)))] :
    let f := X ^ n - C (u : R)
    let B := AdjoinRoot f
    let L := AdjoinRoot (f.map (algebraMap R K))
    letI : Algebra A B := ((algebraMap R B).comp (algebraMap A R)).toAlgebra
    letI : Algebra B L := (adjoinRootGenericMap (K := K) f).toRingHom.toAlgebra
    letI : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
    ∃ j : integralClosure A L →ₐ[A] B,
      (∀ x, algebraMap B L (j x) = (x : L)) ∧ Algebra.Etale R B ∧
      (letI : Algebra (integralClosure A L) B := j.toRingHom.toAlgebra;
        IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) M) B) ∧
      (∀ (q : Ideal (integralClosure A L)) [q.IsPrime],
        Algebra.algebraMapSubmonoid (integralClosure A L) M ≤ q.primeCompl → Algebra.IsUnramifiedAt A q) := by
  let f := X ^ n - C (u : R)
  let B := AdjoinRoot f
  let L := AdjoinRoot (f.map (algebraMap R K))
  letI : Algebra A B := ((algebraMap R B).comp (algebraMap A R)).toAlgebra
  letI : Algebra B L := (adjoinRootGenericMap (K := K) f).toRingHom.toAlgebra
  letI : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower R B L := IsScalarTower.of_algHom (adjoinRootGenericMap (K := K) f)
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A R B,
      ← IsScalarTower.algebraMap_apply R B L]
  letI : IsIntegrallyClosed B := isIntegrallyClosed_adjoinRoot_unit_radical (k := k) (K := K) n hn u
  have hf : f.Monic := monic_X_pow_sub_C _ hn.ne'
  letI : IsFractionRing B L := isFractionRing_adjoinRootGenericMap (K := K) f hf
  letI : Module.Finite R B := hf.finite_adjoinRoot
  letI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  let j : integralClosure A L →ₐ[A] B := integralClosureToChart
  letI : Algebra (integralClosure A L) B := j.toRingHom.toAlgebra
  letI : IsScalarTower A (integralClosure A L) B := IsScalarTower.of_algHom j
  letI : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) M) B :=
    isLocalization_integralClosureChart (Aₘ := R) (L := L) M
  letI : Algebra.Etale R B :=
    etale_adjoinRoot_of_unit_derivative f (isUnit_derivative_adjoinRoot_unit_radical (k := k) n hn u)
  exact ⟨j, algebraMap_integralClosureToChart, inferInstance, inferInstance,
    fun q _ hq => isUnramifiedAt_of_etale_localizationChart (R := R) (B := B) M q hq⟩

set_option maxHeartbeats 1650000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The extension generated by a radical of an element is unramified on a
localization where that element is a unit. -/
theorem exists_radicalExtension_unramifiedOn_localization
    {k A R K : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra A R] [Algebra k R]
    [Field K] [CharZero K] [Algebra A K] [Algebra R K] [IsScalarTower A R K] [IsFractionRing R K]
    (M : Submonoid A) [IsLocalization M R] (n : ℕ) (hn : 0 < n) (x : A) (u : Rˣ)
    (hu : (u : R) = algebraMap A R x)
    (hf : Irreducible ((X : K[X]) ^ n - C (algebraMap A K x))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra A L) (_ : IsScalarTower A K L) (θ : L),
      Module.finrank K L = n ∧ θ ^ n = algebraMap A L x ∧
      ∀ (q : Ideal (integralClosure A L)) [q.IsPrime],
        Algebra.algebraMapSubmonoid (integralClosure A L) M ≤ q.primeCompl → Algebra.IsUnramifiedAt A q := by
  let p := (X : R[X]) ^ n - C (u : R)
  let f := p.map (algebraMap R K)
  have he : f = (X : K[X]) ^ n - C (algebraMap A K x) := by
    simp only [f, p, hu, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      ← IsScalarTower.algebraMap_apply A R K]
  letI : Fact (Irreducible f) := ⟨he.symm ▸ hf⟩
  let B := AdjoinRoot p
  let L := AdjoinRoot f
  let j : B →ₐ[R] L := adjoinRootGenericMap (K := K) p
  letI : Algebra A B := ((algebraMap R B).comp (algebraMap A R)).toAlgebra
  letI : Algebra B L := j.toRingHom.toAlgebra
  letI : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => by
    change j (algebraMap R B (algebraMap A R a)) = algebraMap K L (algebraMap A K a)
    rw [j.commutes, IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply A R K]
  have hRank : Module.finrank K L = n := by
    have hMonic : f.Monic := (monic_X_pow_sub_C _ hn.ne').map _
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hMonic).basis]
    change Fintype.card (Fin f.natDegree) = n
    rw [Fintype.card_fin, he, Polynomial.natDegree_X_pow_sub_C]
  have hroot : aeval (AdjoinRoot.root f) ((X : K[X]) ^ n - C (algebraMap A K x)) = 0 := by
    rw [← he]
    exact (AdjoinRoot.aeval_eq (f := f) f).trans AdjoinRoot.mk_self
  obtain ⟨_, _, _, _, hUnram⟩ := radical_normalization_localizationChart (k := k) (K := K) M n hn u
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f, hRank, ?_, hUnram⟩
  rw [IsScalarTower.algebraMap_apply A K L]
  simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hroot

end

end EValuesFactorization
