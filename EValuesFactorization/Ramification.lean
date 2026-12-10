import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.Data.Int.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! Algebraic steps in §§10 and 12. The geometric construction of the tower of
height-one primes, local rings and valuations supplies the hypotheses. -/

namespace EValuesFactorization

open CategoryTheory
open scoped TensorProduct
universe u

/-- The finite sets of ramified pairs need only have contraction maps.
If there is no compatible sequence, some stage has no ramified pair. -/
theorem exists_empty_stage_of_no_compatible_pair
    (pairs : ℕᵒᵖ ⥤ Type u) [∀ j : ℕᵒᵖ, Finite (pairs.obj j)]
    (none_at_limit : ¬ pairs.sections.Nonempty) :
    ∃ n : ℕ, IsEmpty (pairs.obj (Opposite.op n)) := by
  classical
  by_contra h
  letI : ∀ j : ℕᵒᵖ, Nonempty (pairs.obj j) := fun j => by
    rcases isEmpty_or_nonempty (pairs.obj j) with h' | h'
    · exact False.elim (h ⟨j.unop, h'⟩)
    · exact h'
  exact none_at_limit (nonempty_sections_of_finite_inverse_system pairs)

/-- If the two uniformizers are preserved up to units, their ramification-power
relation is preserved up to units. -/
theorem associated_uniformizer_pow_of_map {R S : Type*}
    [CommMonoid R] [CommMonoid S] (f : R →* S)
    {π τ : R} {π' τ' : S} {e : ℕ}
    (hπ : Associated (f π) π') (hτ : Associated (f τ) τ')
    (h : Associated π (τ ^ e)) : Associated π' (τ' ^ e) := by
  have hh : Associated (f π) (f τ ^ e) := by simpa only [map_pow] using h.map f
  exact hπ.symm.trans (hh.trans hτ.pow_pow)

/-- The exponent of a fixed nonzero nonunit is unique up to associates. -/
theorem uniformizer_exponent_eq_of_associated_powers {R : Type*}
    [CancelCommMonoidWithZero R] {π : R} (hπ : π ≠ 0) (hn : ¬ IsUnit π)
    {m n : ℕ} (h : Associated (π ^ m) (π ^ n)) : m = n :=
  le_antisymm ((pow_dvd_pow_iff hπ hn).mp h.dvd)
    ((pow_dvd_pow_iff hπ hn).mp h.symm.dvd)

/-- If both uniformizers are preserved, the ramification exponent is unchanged. -/
theorem ramification_exponent_eq_of_map {R S : Type*} [CommMonoid R]
    [CancelCommMonoidWithZero S] (f : R →* S)
    {π τ : R} {π' τ' : S} {m n : ℕ} (hτ' : Irreducible τ')
    (hπ : Associated (f π) π') (hτ : Associated (f τ) τ')
    (h : Associated π (τ ^ m)) (h' : Associated π' (τ' ^ n)) : m = n :=
  uniformizer_exponent_eq_of_associated_powers hτ'.ne_zero hτ'.not_isUnit
    ((associated_uniformizer_pow_of_map f hπ hτ h).symm.trans h')

/-- An injective local map into a DVR sends an irreducible to a uniformizer
when the quotient by its image is reduced. -/
theorem irreducible_map_of_reduced_uniformizer_quotient {R S : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Injective f)
    {π : R} (hπ : Irreducible π) (hred : IsReduced (S ⧸ Ideal.span {f π})) :
    Irreducible (f π) := by
  have hπ₀ : f π ≠ 0 := fun eq => hπ.ne_zero (hf (eq.trans (map_zero f).symm))
  have hπu : ¬ IsUnit (f π) := fun hu => hπ.not_isUnit ((isUnit_map_iff f π).mp hu)
  obtain ⟨τ, hτ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπ₀ hτ
  have hedvd : f π ∣ τ ^ e := he.dvd
  have hrad := (Ideal.isRadical_iff_quotient_reduced (Ideal.span {f π})).mpr hred
  have hdvd : f π ∣ τ := Ideal.mem_span_singleton.mp <|
    hrad (Ideal.mem_radical_iff.mpr ⟨e, Ideal.mem_span_singleton.mpr hedvd⟩)
  obtain ⟨s, hs⟩ := hdvd
  rcases hτ.isUnit_or_isUnit hs with hu | hu
  · exact False.elim (hπu hu)
  · rcases hu with ⟨u, hu⟩
    have hassoc : Associated (f π) τ := ⟨u, by rw [hu, ← hs]⟩
    exact hassoc.symm.irreducible hτ

/-- A common uniformizer of ascending DVR subrings is a uniformizer in the union,
and every nonzero element of the union is associated to one of its powers. -/
theorem irreducible_and_associated_pow_of_stable_uniformizer {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (dvr : ∀ i, IsDiscreteValuationRing (A i)) (π : R)
    (memπ : ∀ i, π ∈ A i) (irreducibleπ : ∀ i, Irreducible (⟨π, memπ i⟩ : A i)) :
    Irreducible π ∧ ∀ {x : R}, x ≠ 0 → ∃ n : ℕ, Associated (π ^ n) x := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨i, hi⟩ := cover b
    exact (irreducibleπ i).not_isUnit
      (isUnit_of_mul_eq_one _ (⟨b, hi⟩ : A i) (Subtype.ext hb))
  · intro a b hab
    obtain ⟨i, hi⟩ := cover a
    obtain ⟨j, hj⟩ := cover b
    let k := max i j
    let a' : A k := ⟨a, hA (le_max_left i j) hi⟩
    let b' : A k := ⟨b, hA (le_max_right i j) hj⟩
    have h : (⟨π, memπ k⟩ : A k) = a' * b' := Subtype.ext hab
    exact ((irreducibleπ k).isUnit_or_isUnit h).imp
      (fun ha => ha.map (A k).subtype) (fun hb => hb.map (A k).subtype)
  · intro x hx
    obtain ⟨i, hi⟩ := cover x
    letI := dvr i
    let x' : A i := ⟨x, hi⟩
    have hx' : x' ≠ 0 := fun eq => hx (congrArg Subtype.val eq)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx' (irreducibleπ i)
    exact ⟨n, by simpa only [map_pow] using hn.symm.map (A i).subtype⟩

/-- A union of ascending DVR subrings with a common uniformizer is a DVR. -/
theorem isDiscreteValuationRing_of_stable_uniformizer {R : Type*} [CommRing R] [IsDomain R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (dvr : ∀ i, IsDiscreteValuationRing (A i)) (π : R)
    (memπ : ∀ i, π ∈ A i) (irreducibleπ : ∀ i, Irreducible (⟨π, memπ i⟩ : A i)) :
    IsDiscreteValuationRing R :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, irreducible_and_associated_pow_of_stable_uniformizer A hA cover dvr π memπ irreducibleπ⟩

/-- Compatible prime ideals in ascending subrings give a prime of the union
with the prescribed contractions. -/
theorem exists_limit_prime_of_compatible_stages {R : Type*} [CommRing R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (P : (i : ℕ) → Ideal (A i)) (prime : ∀ i, (P i).IsPrime)
    (compatible : ∀ {i j} (hij : i ≤ j),
      (P j).comap (Subring.inclusion (hA hij)) = P i) :
    ∃ Q : Ideal R, Q.IsPrime ∧ ∀ i, Q.comap (A i).subtype = P i := by
  have mem_stable {i j : ℕ} (hij : i ≤ j) (x : A i) :
      Subring.inclusion (hA hij) x ∈ P j ↔ x ∈ P i := by
    change x ∈ (P j).comap (Subring.inclusion (hA hij)) ↔ x ∈ P i
    rw [compatible hij]
  let Q : Ideal R :=
    { carrier := {x | ∃ (i : ℕ) (hx : x ∈ A i), (⟨x, hx⟩ : A i) ∈ P i}
      zero_mem' := ⟨0, (A 0).zero_mem, (P 0).zero_mem⟩
      add_mem' := by
        rintro x y ⟨i, hxi, hx⟩ ⟨j, hyj, hy⟩
        let k := max i j
        let x' := Subring.inclusion (hA (le_max_left i j)) (⟨x, hxi⟩ : A i)
        let y' := Subring.inclusion (hA (le_max_right i j)) (⟨y, hyj⟩ : A j)
        exact ⟨k, (x' + y').property,
          (P k).add_mem ((mem_stable (le_max_left i j) _).mpr hx)
            ((mem_stable (le_max_right i j) _).mpr hy)⟩
      smul_mem' := by
        rintro a x ⟨i, hxi, hx⟩
        obtain ⟨j, haj⟩ := cover a
        let k := max i j
        let a' : A k := ⟨a, hA (le_max_right i j) haj⟩
        let x' := Subring.inclusion (hA (le_max_left i j)) (⟨x, hxi⟩ : A i)
        exact ⟨k, (a' * x').property,
          (P k).mul_mem_left a' ((mem_stable (le_max_left i j) _).mpr hx)⟩ }
  have hQ (i : ℕ) (x : A i) : (x : R) ∈ Q ↔ x ∈ P i := by
    change (∃ (j : ℕ) (hx : (x : R) ∈ A j), (⟨x, hx⟩ : A j) ∈ P j) ↔ x ∈ P i
    constructor
    · rintro ⟨j, hxj, hx⟩
      exact (mem_stable (le_max_left i j) x).mp
        ((mem_stable (le_max_right i j) (⟨x, hxj⟩ : A j)).mpr hx)
    · exact fun hx => ⟨i, x.property, hx⟩
  refine ⟨Q, ?_, fun i => Ideal.ext (hQ i)⟩
  constructor
  · intro h
    exact ((P 0).ne_top_iff_one.mp (prime 0).ne_top) <|
      (hQ 0 1).mp ((Q.eq_top_iff_one).mp h)
  · intro x y hxy
    obtain ⟨i, hxi⟩ := cover x
    obtain ⟨j, hyj⟩ := cover y
    let k := max i j
    let x' : A k := ⟨x, hA (le_max_left i j) hxi⟩
    let y' : A k := ⟨y, hA (le_max_right i j) hyj⟩
    exact ((prime k).mem_or_mem ((hQ k (x' * y')).mp hxy)).imp
      (hQ k x').mpr (hQ k y').mpr

/-- A nonzero prime below the compatible limit prime is equal to it if the
stage primes are minimal among the nonzero primes. -/
private theorem eq_limit_prime_of_nonzero_prime_le {R : Type*} [CommRing R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (P : (i : ℕ) → Ideal (A i)) (Q J : Ideal R) [J.IsPrime]
    (contraction : ∀ i, Q.comap (A i).subtype = P i)
    (minimal : ∀ (i : ℕ) (I : Ideal (A i)), I.IsPrime → I ≤ P i → I ≠ ⊥ → I = P i)
    (hJ : J ≤ Q) (hnonzero : J ≠ ⊥) : J = Q := by
  obtain ⟨x, hxJ, hx₀⟩ := J.ne_bot_iff.mp hnonzero
  obtain ⟨i, hxi⟩ := cover x
  refine le_antisymm hJ (fun y hy => ?_)
  obtain ⟨j, hyj⟩ := cover y
  let k := max i j
  let x' : A k := ⟨x, hA (le_max_left i j) hxi⟩
  let y' : A k := ⟨y, hA (le_max_right i j) hyj⟩
  have hnonzero' : J.comap (A k).subtype ≠ ⊥ := by
    intro h
    have hx' : x' ∈ J.comap (A k).subtype := hxJ
    rw [h] at hx'
    exact hx₀ (congrArg Subtype.val ((Submodule.mem_bot _).mp hx'))
  have hle : J.comap (A k).subtype ≤ P k :=
    (contraction k) ▸ Ideal.comap_mono hJ
  have heq := minimal k _ (Ideal.comap_isPrime _ _) hle hnonzero'
  have hy' : y' ∈ Q.comap (A k).subtype := hy
  rw [contraction k, ← heq] at hy'
  exact hy'

/-- A height-one prime in a domain is a minimal nonzero prime. -/
theorem height_eq_one_iff_minimal_nonzero {R : Type*} [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] : P.height = 1 ↔
      P ≠ ⊥ ∧ ∀ (Q : Ideal R), Q.IsPrime → Q ≤ P → Q ≠ ⊥ → Q = P := by
  letI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
  have hbot : (⊥ : Ideal R).primeHeight = 0 := by
    apply Order.height_eq_zero.mpr
    intro a _
    exact show (⊥ : Ideal R) ≤ a.asIdeal from bot_le
  rw [Ideal.height_eq_primeHeight]
  constructor
  · intro hheight
    refine ⟨fun h => ?_, fun Q hQ hle hne => ?_⟩
    · subst P
      rw [hbot] at hheight
      exact zero_ne_one hheight
    · by_contra hQP
      letI : Q.IsPrime := hQ
      have hlo := Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hne)
      rw [hbot, zero_add] at hlo
      have hhi := Ideal.primeHeight_add_one_le_of_lt (lt_of_le_of_ne hle hQP)
      rw [hheight] at hhi
      exact (show ¬ ((1 : ℕ∞) + 1 ≤ 1) by decide) ((add_le_add_right hlo 1).trans hhi)
  · rintro ⟨hne, hminimal⟩
    apply le_antisymm
    · change Order.height (⟨P, inferInstance⟩ : PrimeSpectrum R) ≤ 1
      rw [Order.height_eq_iSup_lt_height]
      refine iSup₂_le fun Q hlt => ?_
      have hQ : Q.asIdeal = ⊥ := by
        by_cases hnQ : Q.asIdeal = ⊥
        · exact hnQ
        · exact False.elim ((ne_of_lt hlt) (PrimeSpectrum.ext (hminimal _ Q.isPrime hlt.le hnQ)))
      have hz : Order.height Q = 0 := Order.height_eq_zero.mpr fun y _ =>
        show Q.asIdeal ≤ y.asIdeal from hQ.symm ▸ bot_le
      rw [hz, zero_add]
    · simpa only [hbot, zero_add] using
        Ideal.primeHeight_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hne)

section FactorialPrimes

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- A nonzero element of a prime ideal has a prime divisor in that ideal. -/
theorem exists_prime_dvd_mem {P : Ideal R} (hP : P.IsPrime) {x : R} (hx : x ∈ P) (hx₀ : x ≠ 0) :
    ∃ p : R, Prime p ∧ p ∣ x ∧ p ∈ P := by
  obtain ⟨s, hs, ha⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx₀
  have hprod : s.prod ∈ P := P.mem_of_dvd ha.symm.dvd hx
  obtain ⟨p, hp, hpP⟩ := (hP.multiset_prod_mem_iff_exists_mem s).mp hprod
  exact ⟨p, hs p hp, (Multiset.dvd_prod hp).trans ha.dvd, hpP⟩

/-- In a factorial domain, a prime element generates a height-one prime ideal. -/
theorem height_span_singleton_of_prime {p : R} (hp : Prime p) : (Ideal.span {p}).height = 1 := by
  letI : (Ideal.span ({p} : Set R)).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  apply (height_eq_one_iff_minimal_nonzero (Ideal.span {p})).mpr
  refine ⟨fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h), fun Q hQ hle hQ₀ => ?_⟩
  obtain ⟨x, hx, hx₀⟩ := Q.ne_bot_iff.mp hQ₀
  obtain ⟨q, hq, _, hqQ⟩ := exists_prime_dvd_mem hQ hx hx₀
  have hd : p ∣ q := Ideal.mem_span_singleton.mp (hle hqQ)
  have ha : Associated p q := hp.associated_of_dvd hq hd
  exact le_antisymm hle ((Ideal.span_singleton_le_iff_mem Q).mpr (Q.mem_of_dvd ha.symm.dvd hqQ))

/-- A height-one prime ideal of a factorial domain has a prime generator. -/
theorem exists_prime_span_singleton_of_height_one (P : Ideal R) [P.IsPrime] (hP : P.height = 1) :
    ∃ p : R, Prime p ∧ Ideal.span {p} = P := by
  obtain ⟨hP₀, hmin⟩ := (height_eq_one_iff_minimal_nonzero P).mp hP
  obtain ⟨x, hx, hx₀⟩ := P.ne_bot_iff.mp hP₀
  obtain ⟨p, hp, _, hpP⟩ := exists_prime_dvd_mem inferInstance hx hx₀
  exact ⟨p, hp, hmin _ ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    ((Ideal.span_singleton_le_iff_mem P).mpr hpP) (fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h))⟩

private theorem comap_span_singleton_of_split {S : Type*} [CommRing S] [IsDomain S]
    (f : R →+* S)
    (hcommon : ∀ {p r : R} {q : S}, Irreducible p → Irreducible r → Irreducible q →
      q ∣ f p → q ∣ f r → Associated p r)
    {p : R} (hp : Prime p) {q : S} (hq : Prime q) (hqp : q ∣ f p) :
    (Ideal.span {q}).comap f = Ideal.span {p} := by
  let Q : Ideal S := Ideal.span {q}
  letI : Q.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  apply le_antisymm
  · intro x hx
    by_cases hx₀ : x = 0
    · subst x
      exact (Ideal.span {p}).zero_mem
    · obtain ⟨r, hr, hrx, hrQ⟩ := exists_prime_dvd_mem (Ideal.comap_isPrime f Q) hx hx₀
      have hqr : q ∣ f r := Ideal.mem_span_singleton.mp hrQ
      exact Ideal.mem_span_singleton.mpr ((hcommon hp.irreducible hr.irreducible hq.irreducible hqp hqr).dvd.trans hrx)
  · exact (Ideal.span_singleton_le_iff_mem (Q.comap f)).mpr (Ideal.mem_span_singleton.mpr hqp)

/-- A factorial transition that preserves nonunits and separates the prime
supports of distinct lower prime classes extends every height-one prime. -/
theorem exists_height_one_prime_over_of_split {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] (f : R →+* S) (hf : Function.Injective f)
    (hunit : ∀ p : R, Irreducible p → ¬ IsUnit (f p))
    (hcommon : ∀ {p r : R} {q : S}, Irreducible p → Irreducible r → Irreducible q →
      q ∣ f p → q ∣ f r → Associated p r)
    (P : Ideal R) [P.IsPrime] (hp : P.height = 1) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.height = 1 ∧ Q.comap f = P := by
  obtain ⟨p, hprime, rfl⟩ := exists_prime_span_singleton_of_height_one P hp
  have hp₀ : f p ≠ 0 := fun h => hprime.ne_zero (hf (h.trans f.map_zero.symm))
  obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor (hunit p hprime.irreducible) hp₀
  have hqPrime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  exact ⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).mpr hqPrime,
    height_span_singleton_of_prime hqPrime, comap_span_singleton_of_split f hcommon hprime hqPrime hqp⟩

/-- In a split factorial transition, the height-one extension can be chosen
inside any specified upper prime whose contraction contains the lower prime. -/
theorem exists_height_one_prime_over_of_split_le {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] (f : R →+* S) (hf : Function.Injective f)
    (hcommon : ∀ {p r : R} {q : S}, Irreducible p → Irreducible r → Irreducible q →
      q ∣ f p → q ∣ f r → Associated p r)
    (P : Ideal R) [P.IsPrime] (hp : P.height = 1) (I : Ideal S) [I.IsPrime] (hle : P ≤ I.comap f) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.height = 1 ∧ Q ≤ I ∧ Q.comap f = P := by
  obtain ⟨p, hprime, rfl⟩ := exists_prime_span_singleton_of_height_one P hp
  have hp₀ : f p ≠ 0 := fun h => hprime.ne_zero (hf (h.trans f.map_zero.symm))
  obtain ⟨q, hq, hqp, hqI⟩ := exists_prime_dvd_mem (show I.IsPrime from inferInstance)
    (hle (Ideal.subset_span (by simp))) hp₀
  exact ⟨Ideal.span {q}, (Ideal.span_singleton_prime hq.ne_zero).mpr hq,
    height_span_singleton_of_prime hq, (Ideal.span_singleton_le_iff_mem I).mpr hqI,
    comap_span_singleton_of_split f hcommon hprime hq hqp⟩

end FactorialPrimes

/-- A compatible branch of height-one primes produces a height-one prime in
the union, with all the prescribed contractions. -/
theorem exists_limit_height_one_prime_of_compatible_stages {R : Type*}
    [CommRing R] [IsDomain R]
    (A : ℕ → Subring R) (hA : Monotone A) (cover : ∀ x : R, ∃ i, x ∈ A i)
    (P : (i : ℕ) → Ideal (A i)) (prime : ∀ i, (P i).IsPrime)
    (height : ∀ i, (P i).height = 1)
    (compatible : ∀ {i j} (hij : i ≤ j),
      (P j).comap (Subring.inclusion (hA hij)) = P i) :
    ∃ Q : Ideal R, Q.IsPrime ∧ Q.height = 1 ∧ ∀ i, Q.comap (A i).subtype = P i := by
  obtain ⟨Q, hQ, hcomp⟩ := exists_limit_prime_of_compatible_stages A hA cover P prime compatible
  letI : Q.IsPrime := hQ
  have hstage (i : ℕ) : P i ≠ ⊥ ∧ ∀ (J : Ideal (A i)), J.IsPrime → J ≤ P i → J ≠ ⊥ → J = P i := by
    letI : (P i).IsPrime := prime i
    exact (height_eq_one_iff_minimal_nonzero (P i)).mp (height i)
  refine ⟨Q, hQ, (height_eq_one_iff_minimal_nonzero Q).mpr ⟨?_, ?_⟩, hcomp⟩
  · intro hbot
    have h := hcomp 0
    rw [hbot, Ideal.comap_bot_of_injective (A 0).subtype Subtype.val_injective] at h
    exact (hstage 0).1 h.symm
  · intro J hJ hle hne
    letI : J.IsPrime := hJ
    exact eq_limit_prime_of_nonzero_prime_le A hA cover P Q J hcomp
      (fun i => (hstage i).2) hle hne

/-- A monic irreducible polynomial over a union of ascending subfields is
already defined and irreducible on a finite stage. -/
theorem exists_stage_for_monic_irreducible {F : Type*} [Field F]
    (A : ℕ → Subfield F) (hA : Monotone A) (cover : ∀ x : F, ∃ i, x ∈ A i)
    (p : Polynomial F) (hp : p.Monic) (hirr : Irreducible p) :
    ∃ (i : ℕ) (q : Polynomial (A i)), q.Monic ∧ Irreducible q ∧ q.map (A i).subtype = p ∧
      ∀ j (hij : i ≤ j), Irreducible (q.map (Subfield.inclusion (hA hij))) := by
  classical
  have finite_cover (s : Finset F) : ∃ i, ∀ x ∈ s, x ∈ A i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨i, hi⟩ := cover x
      obtain ⟨j, hj⟩ := ih
      refine ⟨max i j, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hA (le_max_left i j) hi
      · exact hA (le_max_right i j) (hj y hy)
  obtain ⟨i, hi⟩ := finite_cover p.coeffs
  have hlifts : p ∈ Polynomial.lifts (A i).subtype := by
    apply (Polynomial.lifts_iff_coeffs_subset_range p).mpr
    exact fun x hx => ⟨⟨x, hi x hx⟩, rfl⟩
  obtain ⟨q, hq, _, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hp
  refine ⟨i, q, hqm, Polynomial.Monic.irreducible_of_irreducible_map (A i).subtype q hqm
    (hq.symm ▸ hirr), hq, ?_⟩
  intro j hij
  apply Polynomial.Monic.irreducible_of_irreducible_map (A j).subtype _ (hqm.map _)
  rw [Polynomial.map_map, show (A j).subtype.comp (Subfield.inclusion (hA hij)) =
    (A i).subtype from rfl, hq]
  exact hirr

/-- The defining polynomial of a finite separable extension descends to a stage
of an ascending union. This supplies the polynomial in Proposition 14. -/
theorem exists_stage_for_primitive_minpoly {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (A : ℕ → Subfield F) (hA : Monotone A) (cover : ∀ x : F, ∃ i, x ∈ A i) :
    ∃ (x : L) (i : ℕ) (q : Polynomial (A i)),
      IntermediateField.adjoin F {x} = ⊤ ∧
        q.Monic ∧ Irreducible q ∧ q.map (A i).subtype = minpoly F x ∧
        ∀ j (hij : i ≤ j), Irreducible (q.map (Subfield.inclusion (hA hij))) := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element F L
  have hint := Algebra.IsSeparable.isIntegral F x
  obtain ⟨i, q, hqm, hqi, hq, hqi'⟩ := exists_stage_for_monic_irreducible A hA cover (minpoly F x)
    (minpoly.monic hint) (minpoly.irreducible hint)
  exact ⟨x, i, q, hx, hqm, hqi, hq, hqi'⟩

/-- A normal tensor model with the prescribed fraction field identifies the
normalization. A finite algebra over a Noetherian stage then gives both finiteness
and finite presentation after base change. -/
theorem normalization_of_tensor_model {R A B L : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Module.Finite R A]
    [CommRing B] [Algebra R B] [Field L] [Algebra B L]
    [IsDomain (B ⊗[R] A)] [IsIntegrallyClosed (B ⊗[R] A)]
    [Algebra (B ⊗[R] A) L] [IsScalarTower B (B ⊗[R] A) L]
    [IsFractionRing (B ⊗[R] A) L] :
    IsIntegralClosure (B ⊗[R] A) B L ∧
      Module.Finite B (integralClosure B L) ∧ Algebra.FinitePresentation B (integralClosure B L) := by
  letI : IsIntegralClosure (B ⊗[R] A) B L := by
    refine ⟨IsFractionRing.injective (B ⊗[R] A) L, ?_⟩
    intro x
    constructor
    · intro hx
      exact (isIntegrallyClosed_iff L).mp (inferInstance : IsIntegrallyClosed (B ⊗[R] A))
        (hx.tower_top (A := B ⊗[R] A))
    · rintro ⟨y, rfl⟩
      exact (IsIntegral.of_finite (R := B) y).algebraMap
  let e := IsIntegralClosure.equiv B (B ⊗[R] A) L (integralClosure B L)
  letI : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, Module.Finite.of_surjective e.toLinearMap e.surjective,
    Algebra.FinitePresentation.equiv e⟩

/-- An element in every positive power image has trivial value under every
integer-valued multiplicative homomorphism. -/
theorem integer_value_eq_one_of_all_positive_powers {G : Type*} [Monoid G]
    (v : G →* Multiplicative ℤ) {x : G}
    (hx : ∀ n : ℕ, 0 < n → ∃ y : G, y ^ n = x) : v x = 1 := by
  let a := (v x).toAdd
  let n : ℕ := a.natAbs + 1
  obtain ⟨y, hy⟩ := hx n (Nat.succ_pos _)
  have hd : (n : ℤ) ∣ a := by
    refine ⟨(v y).toAdd, ?_⟩
    simpa only [a, map_pow, toAdd_pow, nsmul_eq_mul] using
      (congrArg (fun r => (v r).toAdd) hy).symm
  apply Multiplicative.toAdd.injective
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_self a.natAbs)

/-- The unit group in an intersection of discrete valuation rings is determined
by the abstract fraction field when the unit group is divisible. -/
theorem mem_units_image_iff_all_positive_powers {F : Type*} [Field F]
    (R : Subring F) {ι : Type*} (v : ι → Fˣ →* Multiplicative ℤ)
    (intersection : ∀ x : Fˣ, (x : F) ∈ R ↔ ∀ i, 0 ≤ (v i x).toAdd)
    (roots : ∀ n : ℕ, 0 < n → Function.Surjective (fun u : Rˣ => u ^ n)) (x : Fˣ) :
    x ∈ Set.range (Units.map R.subtype.toMonoidHom) ↔
      ∀ n : ℕ, 0 < n → ∃ y : Fˣ, y ^ n = x := by
  constructor
  · rintro ⟨u, rfl⟩ n hn
    obtain ⟨w, hw⟩ := roots n hn u
    change w ^ n = u at hw
    exact ⟨Units.map R.subtype.toMonoidHom w, by rw [← map_pow, hw]⟩
  · intro hx
    have hv (i : ι) : v i x = 1 := integer_value_eq_one_of_all_positive_powers (v i) hx
    let a : R := ⟨(x : F), (intersection x).mpr (by simp [hv])⟩
    let b : R := ⟨(↑(x⁻¹) : F), (intersection x⁻¹).mpr (by simp [map_inv, hv])⟩
    have hab : a * b = 1 := Subtype.ext x.val_inv
    exact ⟨Units.mkOfMulEqOne a b hab, Units.ext rfl⟩

end EValuesFactorization
