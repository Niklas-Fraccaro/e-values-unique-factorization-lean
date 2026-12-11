import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Normality of polynomial charts over an infinite coefficient field. -/

namespace EValuesFactorization

open Polynomial
open scoped nonZeroDivisors

private theorem exists_polynomial_of_evaluations
    {k A K : Type*} [Field k] [Infinite k] [CommRing A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    (f : K[X])
    (hEval : ∀ a : k, ∃ b : A, algebraMap A K b = f.eval (algebraMap k K a)) :
    ∃ g : A[X], g.map (algebraMap A K) = f := by
  classical
  let n := f.natDegree + 1
  let s : Finset (Fin n) := Finset.univ
  let a : Fin n → k := fun i => Infinite.natEmbedding k i.val
  let v : Fin n → K := fun i => algebraMap k K (a i)
  have hv : Function.Injective v := (RingHom.injective (algebraMap k K)).comp
    ((Infinite.natEmbedding k).injective.comp Fin.val_injective)
  choose r hr using fun i : Fin n => hEval (a i)
  have hBasis (i : Fin n) :
      ((Lagrange.basis s a i).map (algebraMap k A)).map (algebraMap A K) =
        Lagrange.basis s v i := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k A K]
    simp [Lagrange.basis, Lagrange.basisDivisor, v, Polynomial.map_prod]
  have hDegree : f.degree < s.card := by
    rw [show s.card = f.natDegree + 1 by simp [s, n]]
    exact (degree_le_natDegree (p := f)).trans_lt (by exact_mod_cast Nat.lt_succ_self f.natDegree)
  refine ⟨∑ i ∈ s, C (r i) * (Lagrange.basis s a i).map (algebraMap k A), ?_⟩
  rw [Lagrange.eq_interpolate hv.injOn hDegree]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hBasis, hr,
    Lagrange.interpolate_apply]
  rfl

/-- Localizing a polynomial ring at the nonzero constants gives the
polynomial ring over the coefficient fraction field. -/
theorem polynomial_isLocalization_constants
    {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] :
    letI : Algebra A[X] K[X] := (Polynomial.mapRingHom (algebraMap A K)).toAlgebra
    IsLocalization (A⁰.map (C : A →+* A[X])) K[X] := by
  let f := Polynomial.mapRingHom (algebraMap A K)
  letI : Algebra A[X] K[X] := f.toAlgebra
  have hf : Function.Injective f :=
    Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    change IsUnit ((C a).map (algebraMap A K))
    rw [Polynomial.map_C]
    exact (IsLocalization.map_units K (⟨a, ha⟩ : A⁰)).map (C : K →+* K[X])
  · intro p
    obtain ⟨a, ha⟩ := IsLocalization.integerNormalization_map_to_map A⁰ p
    refine ⟨⟨IsLocalization.integerNormalization A⁰ p, ⟨C a, a, a.property, rfl⟩⟩, ?_⟩
    change p * (C (a : A)).map (algebraMap A K) =
      (IsLocalization.integerNormalization A⁰ p).map (algebraMap A K)
    rw [ha, Polynomial.map_C, mul_comm, Polynomial.C_mul']
    exact IsScalarTower.algebraMap_smul K (a : A) p
  · intro x y heq
    exact ⟨1, by rw [hf heq]⟩

/-- Localizing the coefficients before taking fractions preserves the
fraction field of the polynomial ring. -/
theorem isFractionRing_polynomial_of_coefficient_fractionRing
    {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K[X] L] [IsFractionRing K[X] L] :
    letI : Algebra R[X] K[X] := (Polynomial.mapRingHom (algebraMap R K)).toAlgebra
    letI : Algebra R[X] L := ((algebraMap K[X] L).comp (algebraMap R[X] K[X])).toAlgebra
    IsFractionRing R[X] L := by
  let f := Polynomial.mapRingHom (algebraMap R K)
  letI : Algebra R[X] K[X] := f.toAlgebra
  letI : Algebra R[X] L := ((algebraMap K[X] L).comp f).toAlgebra
  letI : IsScalarTower R[X] K[X] L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let M := R⁰.map (C : R →+* R[X])
  letI : IsLocalization M K[X] := polynomial_isLocalization_constants
  have hf : Function.Injective f :=
    Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  have hSub : (K[X]⁰).comap (algebraMap R[X] K[X]) = R[X]⁰ := by
    ext p
    change f p ∈ K[X]⁰ ↔ p ∈ R[X]⁰
    rw [mem_nonZeroDivisors_iff_ne_zero, mem_nonZeroDivisors_iff_ne_zero, map_ne_zero_iff _ hf]
  change IsLocalization (R[X]⁰) L
  rw [← hSub]
  exact IsLocalization.localization_localization_isLocalization_of_has_all_units M K[X]⁰ L
    (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr hz.ne_zero)

/-- Polynomial extension preserves normality for algebras over an infinite
field. The coefficients of a polynomial over the fraction field descend by
interpolation at points of the coefficient field. -/
theorem isIntegrallyClosed_polynomial_of_infinite_field
    {k A : Type*} [Field k] [Infinite k] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra k A] : IsIntegrallyClosed A[X] := by
  let K := FractionRing A
  let E := FractionRing K[X]
  letI : Algebra k K := ((algebraMap A K).comp (algebraMap k A)).toAlgebra
  letI : SMul k K := (inferInstance : Algebra k K).toSMul
  letI : SMul A K := (inferInstance : Algebra A K).toSMul
  letI : IsScalarTower k A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := Polynomial.mapRingHom (algebraMap A K)
  letI : Algebra A[X] K[X] := f.toAlgebra
  letI : Algebra A[X] E := ((algebraMap K[X] E).comp f).toAlgebra
  letI : SMul A[X] E := (inferInstance : Algebra A[X] E).toSMul
  letI : SMul K[X] E := (inferInstance : Algebra K[X] E).toSMul
  letI : IsScalarTower A[X] K[X] E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing A[X] E :=
    isFractionRing_polynomial_of_coefficient_fractionRing (K := K)
  apply (isIntegrallyClosed_iff E).mpr
  intro z hz
  letI : UniqueFactorizationMonoid K[X] := Polynomial.uniqueFactorizationMonoid
  obtain ⟨p, hp⟩ := UniqueFactorizationMonoid.integer_of_integral
    (A := K[X]) (K := E) (hz.tower_top (A := K[X]))
  have hpInt : IsIntegral A[X] p := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A[X] K[X] E)
      (IsFractionRing.injective K[X] E)).1
    change IsIntegral A[X] (algebraMap K[X] E p)
    exact hp.symm ▸ hz
  have hEval (a : k) : ∃ b : A, algebraMap A K b = p.eval (algebraMap k K a) := by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    apply IsIntegral.map_of_comp_eq (evalRingHom (algebraMap k A a))
      (evalRingHom (algebraMap k K a)) _ hpInt
    apply RingHom.ext
    intro y
    change algebraMap A K (y.eval (algebraMap k A a)) =
      (y.map (algebraMap A K)).eval (algebraMap k K a)
    rw [IsScalarTower.algebraMap_apply k A K, Polynomial.eval_map, Polynomial.eval₂_hom]
  obtain ⟨q, hq⟩ := exists_polynomial_of_evaluations p hEval
  refine ⟨q, ?_⟩
  rw [IsScalarTower.algebraMap_apply A[X] K[X] E]
  exact (congrArg (algebraMap K[X] E) hq).trans hp

private theorem isIntegrallyClosed_of_ringEquiv
    {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsIntegrallyClosed A] (e : A ≃+* B) : IsIntegrallyClosed B := by
  let K := FractionRing A
  letI : Algebra B K := ((algebraMap A K).comp e.symm.toRingHom).toAlgebra
  letI : IsFractionRing B K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := K) e).1 inferInstance
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  have hx' : IsIntegral A x :=
    IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K) (RingHom.ext fun _ => rfl) hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
  refine ⟨e y, ?_⟩
  change algebraMap A K (e.symm (e y)) = x
  rw [e.symm_apply_apply, hy]

/-- Normality of a domain is preserved by ring isomorphisms. -/
theorem isIntegrallyClosed_of_equiv {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsIntegrallyClosed A] (e : A ≃+* B) : IsIntegrallyClosed B :=
  isIntegrallyClosed_of_ringEquiv e

/-- Every polynomial chart in finitely many variables over a normal
algebra over an infinite field is normal. -/
theorem isIntegrallyClosed_mvPolynomial_of_infinite_field
    {k A ι : Type*} [Field k] [Infinite k] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra k A] [Finite ι] : IsIntegrallyClosed (MvPolynomial ι A) := by
  have hn (n : ℕ) : IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
    induction n with
    | zero => exact isIntegrallyClosed_of_ringEquiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
    | succ n ih =>
      letI : IsIntegrallyClosed (MvPolynomial (Fin n) A) := ih
      letI : IsIntegrallyClosed (Polynomial (MvPolynomial (Fin n) A)) :=
        isIntegrallyClosed_polynomial_of_infinite_field (k := k)
      exact isIntegrallyClosed_of_ringEquiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
  letI := Fintype.ofFinite ι
  letI : IsIntegrallyClosed (MvPolynomial (Fin (Fintype.card ι)) A) := hn _
  exact isIntegrallyClosed_of_ringEquiv (MvPolynomial.renameEquiv A (Fintype.equivFin ι)).symm.toRingEquiv

/-- Localization of a finite polynomial chart, for example along some of
its variables, preserves normality. -/
theorem isIntegrallyClosed_localizedPolynomial_of_infinite_field
    {k A ι S : Type*} [Field k] [Infinite k] [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra k A] [Finite ι]
    [CommRing S] [Algebra (MvPolynomial ι A) S]
    (M : Submonoid (MvPolynomial ι A)) (hM : M ≤ (MvPolynomial ι A)⁰)
    [IsLocalization M S] : IsIntegrallyClosed S := by
  letI : IsIntegrallyClosed (MvPolynomial ι A) :=
    isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
  exact isIntegrallyClosed_of_isLocalization S M hM

/-- A domain is normal if it admits a cover by normal principal opens. -/
theorem isIntegrallyClosed_of_principal_open_cover
    {S : Type*} [CommRing S] [IsDomain S] (s : Set S) (hCover : Ideal.span s = ⊤)
    (hNormal : ∀ d ∈ s, IsIntegrallyClosed (Localization.Away d)) :
    IsIntegrallyClosed S := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro q _ hq
  letI : q.IsMaximal := hq
  obtain ⟨d, hd, hdq⟩ : ∃ d ∈ s, d ∉ q := by
    by_contra! hAll
    exact hq.ne_top (top_le_iff.mp (hCover ▸ Ideal.span_le.mpr hAll))
  let M := Submonoid.powers d
  let A := Localization.Away d
  let B := Localization.AtPrime q
  have hM : M ≤ q.primeCompl := Submonoid.powers_le.mpr hdq
  have hM₀ : M ≤ S⁰ := hM.trans q.primeCompl_le_nonZeroDivisors
  letI : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors S hM₀
  letI : IsIntegrallyClosed A := hNormal d hd
  letI : Algebra A B := IsLocalization.localizationAlgebraOfSubmonoidLe A B M q.primeCompl hM
  letI : IsScalarTower S A B :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A B M q.primeCompl hM
  let N := q.primeCompl.map (algebraMap S A)
  letI : IsLocalization N B := IsLocalization.isLocalization_of_submonoid_le A B M q.primeCompl hM
  have hN : N ≤ A⁰ := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsLocalization.injective A hM₀)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (q.primeCompl_le_nonZeroDivisors hx)))
  exact isIntegrallyClosed_of_isLocalization B N hN

end EValuesFactorization
