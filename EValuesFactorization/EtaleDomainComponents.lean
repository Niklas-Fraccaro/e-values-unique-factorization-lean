import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! The finite product of domain components of a locally integral Noetherian ring. -/

namespace EValuesFactorization

noncomputable section

private theorem minimalPrime_eq_localKernel {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime]
    [IsDomain (Localization.AtPrime q)] {p : Ideal A} (hp : p ∈ minimalPrimes A) (hle : p ≤ q) :
    p = RingHom.ker (algebraMap A (Localization.AtPrime q)) := by
  let L := Localization.AtPrime q
  let M := q.primeCompl
  let f := algebraMap A L
  have hd : Disjoint (M : Set A) (p : Set A) := Set.disjoint_left.mpr fun _ hr hp' => hr (hle hp')
  have hc := IsLocalization.comap_map_of_isPrime_disjoint M L p hp.1.1 hd
  have hMin : p.map f ∈ (⊥ : Ideal L).minimalPrimes := by
    rw [← Ideal.map_bot (f := f), IsLocalization.minimalPrimes_map M L ⊥]
    change (p.map f).comap f ∈ minimalPrimes A
    rwa [hc]
  have hUnique : (⊥ : Ideal L).minimalPrimes = {⊥} := by
    rw [Ideal.minimalPrimes_eq_subsingleton (Ideal.bot_prime (α := L)).isPrimary,
      Ideal.radical_bot_of_noZeroDivisors]
  have he : p.map f = ⊥ := by simpa only [hUnique, Set.mem_singleton_iff] using hMin
  rw [← hc, he]
  rfl

/-- In a Noetherian ring with domain localizations at all prime ideals, the
quotients by the minimal primes give its product decomposition. -/
def algEquivPiMinimalPrimesOfLocalDomains
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A]
    (hLoc : ∀ p : PrimeSpectrum A, IsDomain (Localization.AtPrime p.asIdeal)) :
    A ≃ₐ[R] ((i : minimalPrimes A) → A ⧸ (i : Ideal A)) := by
  classical
  letI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  let f : A →ₐ[R] ((i : minimalPrimes A) → A ⧸ (i : Ideal A)) :=
    Pi.algHom R _ fun i => Ideal.Quotient.mkₐ R (i : Ideal A)
  have hCoprime : Pairwise fun i j : minimalPrimes A => IsCoprime (i : Ideal A) (j : Ideal A) := by
    intro i j hij
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ h
    letI : q.IsMaximal := hq
    letI : IsDomain (Localization.AtPrime q) := hLoc ⟨q, hq.isPrime⟩
    have hi := minimalPrime_eq_localKernel q i.property (le_sup_left.trans hle)
    have hj := minimalPrime_eq_localKernel q j.property (le_sup_right.trans hle)
    exact hij (Subtype.ext (hi.trans hj.symm))
  refine AlgEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply eq_zero_of_localization
    intro q hq
    letI : q.IsPrime := hq.isPrime
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q) bot_le
    letI : IsDomain (Localization.AtPrime q) := hLoc ⟨q, hq.isPrime⟩
    have hm : x ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx ⟨p, hp⟩)
    rw [minimalPrime_eq_localKernel q hp hpq] at hm
    exact hm
  · intro y
    obtain ⟨x, hx⟩ := Ideal.pi_quotient_surjective hCoprime y
    exact ⟨x, funext hx⟩

/-- Components of a finite étale algebra over a Noetherian ring are finite
étale when the local rings of the algebra are domains. -/
theorem finiteEtale_minimalPrime_of_localDomains
    {R A : Type} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] [Algebra.Etale R A]
    (hLoc : ∀ p : PrimeSpectrum A, IsDomain (Localization.AtPrime p.asIdeal)) (i : minimalPrimes A) :
    Module.Finite R (A ⧸ (i : Ideal A)) ∧ Algebra.Etale R (A ⧸ (i : Ideal A)) := by
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite R A
  letI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  let e := algEquivPiMinimalPrimesOfLocalDomains (R := R) hLoc
  have hFormallyEtale := Algebra.FormallyEtale.of_equiv e
  letI : Module.Finite R (A ⧸ (i : Ideal A)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (i : Ideal A)).toLinearMap Ideal.Quotient.mk_surjective
  exact ⟨inferInstance, ⟨(Algebra.FormallyEtale.pi_iff _).mp hFormallyEtale i,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩⟩

end

end EValuesFactorization
