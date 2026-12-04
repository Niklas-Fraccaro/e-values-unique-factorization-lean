import EValuesFactorization.HeightOneRamificationTransition
import EValuesFactorization.Ramification

/-! The inverse system of height-one ramification primes and its limit pairs. -/

namespace EValuesFactorization

open CategoryTheory Opposite

universe u

section Tower

variable {R S : Type u} [CommRing R] [CommRing S]
  (A : ℕ → Subring R) (D : ℕ → Subring S) (hD : Monotone D)
  [∀ i, Algebra (A i) (D i)]

variable (hContract : ∀ {i j : ℕ} (hij : i ≤ j) {Q : PrimeSpectrum (D j)},
  Q ∈ heightOneRamificationPrimes (A j) (D j) →
    PrimeSpectrum.comap (Subring.inclusion (hD hij)) Q ∈ heightOneRamificationPrimes (A i) (D i))

/-- The maps in the inverse system are the actual contractions of the upper
prime ideals. The lower prime of a pair is determined by the upper prime. -/
def heightOneRamificationSystem : ℕᵒᵖ ⥤ Type u where
  obj i := ↥(heightOneRamificationPrimes (A i.unop) (D i.unop))
  map f Q := ⟨PrimeSpectrum.comap (Subring.inclusion (hD (leOfHom f.unop))) Q.1,
    hContract (leOfHom f.unop) Q.2⟩
  map_id i := by
    apply types_ext
    intro Q
    exact Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
  map_comp f g := by
    apply types_ext
    intro Q
    exact Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))

variable [IsDomain R] [IsDomain S] [Algebra R S]
  (hA : Monotone A) (coverA : ∀ x : R, ∃ i, x ∈ A i) (coverD : ∀ y : S, ∃ i, y ∈ D i)
  (hScalars : ∀ (i : ℕ) (x : A i),
    (algebraMap (A i) (D i) x : S) = algebraMap R S (x : R))
  [∀ i, Algebra.IsIntegral (A i) (D i)] [∀ i, Algebra.HasGoingDown (A i) (D i)]

include hA coverA coverD hScalars in
/-- A compatible family of stage ramification primes determines a
height-one pair in the two unions with the prescribed stage contractions. -/
theorem exists_heightOne_pair_of_ramification_section
    (s : (heightOneRamificationSystem A D hD hContract).sections) :
    ∃ (P : PrimeSpectrum R) (Q : PrimeSpectrum S),
      P = PrimeSpectrum.comap (algebraMap R S) Q ∧
      P.asIdeal.height = 1 ∧ Q.asIdeal.height = 1 ∧
      ∀ i, PrimeSpectrum.comap (D i).subtype Q ∈ heightOneRamificationPrimes (A i) (D i) := by
  let Qs (i : ℕ) : PrimeSpectrum (D i) := (s.1 (op i)).1
  have hRam (i : ℕ) : Qs i ∈ heightOneRamificationPrimes (A i) (D i) := (s.1 (op i)).2
  have hComp {i j : ℕ} (hij : i ≤ j) :
      (Qs j).asIdeal.comap (Subring.inclusion (hD hij)) = (Qs i).asIdeal := by
    have h := s.2 (homOfLE hij).op
    exact congrArg (fun q => q.1.asIdeal) h
  obtain ⟨q, hq, hqHeight, hqComp⟩ :=
    exists_limit_height_one_prime_of_compatible_stages D hD coverD
      (fun i => (Qs i).asIdeal) (fun i => (Qs i).isPrime) (fun i => (hRam i).1) hComp
  let Q : PrimeSpectrum S := ⟨q, hq⟩
  let P := PrimeSpectrum.comap (algebraMap R S) Q
  have hQ (i : ℕ) : PrimeSpectrum.comap (D i).subtype Q = Qs i :=
    PrimeSpectrum.ext (hqComp i)
  have hP (i : ℕ) : P.asIdeal.comap (A i).subtype = (Qs i).asIdeal.under (A i) := by
    have heq : P.asIdeal.comap (A i).subtype =
        ((PrimeSpectrum.comap (D i).subtype Q).asIdeal).under (A i) :=
      Ideal.ext fun x => by
        change algebraMap R S (x : R) ∈ Q.asIdeal ↔
          (algebraMap (A i) (D i) x : S) ∈ Q.asIdeal
        rw [hScalars i x]
    rw [hQ i] at heq
    exact heq
  have hPHeight (i : ℕ) : (P.asIdeal.comap (A i).subtype).height = 1 := by
    rw [hP i, ← height_eq_of_integral_hasGoingDown (Qs i).asIdeal]
    exact (hRam i).1
  obtain ⟨p, _, hpHeight, hpComp⟩ :=
    exists_limit_height_one_prime_of_compatible_stages A hA coverA
      (fun i => P.asIdeal.comap (A i).subtype) (fun _ => Ideal.comap_isPrime _ _)
      hPHeight (fun _ => Ideal.ext fun _ => Iff.rfl)
  have hp : p = P.asIdeal := by
    apply Ideal.ext
    intro x
    obtain ⟨i, hi⟩ := coverA x
    let y : A i := ⟨x, hi⟩
    change y ∈ p.comap (A i).subtype ↔ y ∈ P.asIdeal.comap (A i).subtype
    rw [hpComp i]
  refine ⟨P, Q, rfl, hp ▸ hpHeight, hqHeight, fun i => ?_⟩
  rw [hQ i]
  exact hRam i

variable [∀ i, IsNoetherianRing (D i)] [∀ i, Algebra.EssFiniteType (A i) (D i)]

include hD hContract hA coverA coverD hScalars in
/-- If the unions have no height-one pair whose stage contractions are
all ramified, then one stage already has no height-one ramification primes.
Only generic unramifiedness of each stage is required for finiteness of the
inverse system. -/
theorem exists_stage_without_heightOne_ramification_of_no_limit_pair
    (hGeneric : ∀ i, @Algebra.IsUnramifiedAt (A i) (D i) _ _ _ ⊥ Ideal.bot_prime)
    (hNone : ¬∃ (P : PrimeSpectrum R) (Q : PrimeSpectrum S),
      P = PrimeSpectrum.comap (algebraMap R S) Q ∧
      P.asIdeal.height = 1 ∧ Q.asIdeal.height = 1 ∧
      ∀ i, PrimeSpectrum.comap (D i).subtype Q ∈ heightOneRamificationPrimes (A i) (D i)) :
    ∃ i, heightOneRamificationPrimes (A i) (D i) = ∅ := by
  let F := heightOneRamificationSystem A D hD hContract
  letI (i : ℕᵒᵖ) : Finite (F.obj i) := (finite_height_one_not_isUnramifiedAt (hGeneric i.unop)).to_subtype
  have hNoSections : ¬F.sections.Nonempty := by
    rintro ⟨s, hs⟩
    exact hNone (exists_heightOne_pair_of_ramification_section A D hD hContract hA
      coverA coverD hScalars ⟨s, hs⟩)
  obtain ⟨i, hi⟩ := exists_empty_stage_of_no_compatible_pair F hNoSections
  refine ⟨i, Set.eq_empty_iff_forall_not_mem.mpr fun Q hQ => hi.false ⟨Q, hQ⟩⟩

end Tower

end EValuesFactorization
