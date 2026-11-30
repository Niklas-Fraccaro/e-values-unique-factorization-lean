import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! Factoriality descends to localizations, as used for the Laurent lattice stages. -/

namespace EValuesFactorization

section

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  (M : Submonoid R) [IsLocalization M S]

open scoped nonZeroDivisors

include S in
private theorem localizationDenominators_ne_zero : M ≤ R⁰ := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  have hu := IsLocalization.map_units (M := M) S ⟨x, hx⟩
  exact hu.ne_zero (by change algebraMap R S x = 0; rw [h, map_zero])

include M

/-- An old prime that does not become a unit remains prime in the localization. -/
theorem prime_algebraMap_of_isLocalization {p : R} (hp : Prime p)
    (hu : ¬ IsUnit (algebraMap R S p)) : Prime (algebraMap R S p) := by
  have hinj := IsLocalization.injective S (localizationDenominators_ne_zero (S := S) M)
  have hne : algebraMap R S p ≠ 0 := fun hz => hp.ne_zero (hinj (hz.trans (map_zero _).symm))
  let I : Ideal R := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hd : Disjoint (M : Set R) (I : Set R) := Set.disjoint_left.mpr (fun x hx hpx =>
    hu ((IsLocalization.algebraMap_isUnit_iff (M := M)).mpr
      ⟨x, hx, Ideal.mem_span_singleton.mp hpx⟩))
  have hm := IsLocalization.isPrime_of_isPrime_disjoint M S I hI hd
  change (Ideal.map (algebraMap R S) (Ideal.span {p})).IsPrime at hm
  rw [Ideal.map_span, Set.image_singleton] at hm
  exact (Ideal.span_singleton_prime hne).mp hm

private theorem localized_prime_product (s : Multiset R) (hs : ∀ p ∈ s, Prime p) :
    ∃ t : Multiset S, (∀ p ∈ t, Prime p) ∧ Associated t.prod (algebraMap R S s.prod) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [Associated.refl]⟩
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self _ _)
    obtain ⟨t, hprime, hprod⟩ := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    by_cases hu : IsUnit (algebraMap R S p)
    · refine ⟨t, hprime, ?_⟩
      rw [Multiset.prod_cons, map_mul]
      exact hprod.trans (associated_unit_mul_left _ _ hu).symm
    · refine ⟨algebraMap R S p ::ₘ t, ?_, ?_⟩
      · intro q hq
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · exact prime_algebraMap_of_isLocalization M hp hu
        · exact hprime _ hq
      · rw [Multiset.prod_cons, Multiset.prod_cons, map_mul]
        exact hprod.mul_left _

/-- Localizing a factorial domain produces a factorial domain. -/
theorem uniqueFactorizationMonoid_of_isLocalization [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid S := by
  refine UniqueFactorizationMonoid.iff_exists_prime_factors.mpr ?_
  intro x hx
  obtain ⟨⟨a, m⟩, hfrac⟩ := IsLocalization.surj M x
  have hm := IsLocalization.map_units S m
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hfrac
    exact (mul_ne_zero hx hm.ne_zero) hfrac
  obtain ⟨s, hp, hprod⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
  obtain ⟨t, ht, hrel⟩ := localized_prime_product (S := S) M s hp
  have hassoc : Associated (algebraMap R S a) x := by
    rw [← hfrac]
    exact associated_mul_unit_left _ _ hm
  exact ⟨t, ht, hrel.trans ((hprod.map (algebraMap R S)).trans hassoc)⟩

end
end EValuesFactorization
