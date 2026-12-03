import EValuesFactorization.NormalBoundaryPrimes
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Local rings of generic curves can test rational boundary equations. -/

namespace EValuesFactorization

noncomputable section

open IsLocalRing

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsLocalRing B]

omit [IsLocalRing B] in
/-- An injective local homomorphism out of a discrete valuation ring
reflects divisibility. -/
theorem dvd_of_dvd_localRingHom (f : A →+* B) [IsLocalHom f]
    (hf : Function.Injective f) {a b : A} (h : f a ∣ f b) : a ∣ b := by
  by_contra hn
  have hdiv : b ∣ a := (ValuationRing.dvd_total a b).resolve_left hn
  obtain ⟨c, hc⟩ := hdiv
  have hb : b ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero a)
  have hfb : f b ≠ 0 := fun h => hb (hf (h.trans (map_zero f).symm))
  obtain ⟨e, he⟩ := h
  rw [hc, map_mul, mul_assoc] at he
  have he' : f c * e = 1 := mul_left_cancel₀ hfb (he.symm.trans (mul_one _).symm)
  have hcU : IsUnit c := IsLocalHom.map_nonunit c (isUnit_iff_exists_inv.mpr ⟨e, he'⟩)
  exact hn (hc ▸ hcU.mul_right_dvd.mpr dvd_rfl)

/-- If the image of an element generates the maximal ideal at the generic
point of a curve, that element already generates the boundary maximal ideal. -/
theorem span_singleton_eq_maximalIdeal_of_localRingHom
    (f : A →+* B) [IsLocalHom f] (hf : Function.Injective f) {a : A}
    (h : Ideal.span ({f a} : Set B) = maximalIdeal B) :
    Ideal.span ({a} : Set A) = maximalIdeal A := by
  refine le_antisymm ?_ ?_
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    have ha : f a ∈ maximalIdeal B := h ▸ Ideal.subset_span (by simp)
    exact (mem_maximalIdeal _).mpr (fun haU => (mem_maximalIdeal _).mp ha (haU.map f))
  · intro x hx
    apply Ideal.mem_span_singleton.mpr (dvd_of_dvd_localRingHom f hf ?_)
    apply Ideal.mem_span_singleton.mp
    rw [h]
    exact map_nonunit f x hx

omit [IsLocalRing B] in
/-- A polynomial curve identity descends to an equation in the source
valuation ring whenever the map is an injective local homomorphism. -/
theorem exists_local_equation_of_curve (f : A →+* B) [IsLocalHom f]
    (hf : Function.Injective f) {a b : A} (hb : b ≠ 0) {t : B} (ht : f a = f b * t) :
    ∃ e : A, a = b * e ∧ f e = t := by
  obtain ⟨e, he⟩ := dvd_of_dvd_localRingHom f hf (show f b ∣ f a from ⟨t, ht⟩)
  have hfb : f b ≠ 0 := fun h => hb (hf (h.trans (map_zero f).symm))
  refine ⟨e, he, mul_left_cancel₀ hfb ?_⟩
  rw [← map_mul, ← he, ht]

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
/-- A nonzero prime lying under a prime with discrete valuation local ring
is necessarily that prime. -/
theorem eq_of_nonzero_prime_below_discreteValuationLocalization
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime] (hP : P ≠ ⊥) (hPQ : P ≤ Q)
    [IsDiscreteValuationRing (Localization.AtPrime Q)] : P = Q := by
  let S := Localization.AtPrime Q
  let g := algebraMap R S
  have hDisj : Disjoint (Q.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun _ h h' => h (hPQ h')
  have hPrime : (P.map g).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl S P inferInstance hDisj
  have hMap : (P.map g).comap g = P :=
    IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl S P inferInstance hDisj
  have hNZ : P.map g ≠ ⊥ := by
    intro hBot
    apply hP
    rw [← hMap, hBot]
    change RingHom.ker g = ⊥
    exact (RingHom.injective_iff_ker_eq_bot g).mp
      (IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors)
  obtain ⟨_, M, hM, hUnique⟩ :=
    (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime S).mp inferInstance
  have hEq : P.map g = maximalIdeal S :=
    (hUnique _ ⟨hNZ, hPrime⟩).trans
      (hUnique _ ⟨IsDiscreteValuationRing.not_a_field S, inferInstance⟩).symm
  rw [← hMap, hEq, Localization.AtPrime.comap_maximalIdeal (I := Q)]

/-- A rational boundary function which is regular in every height-one local
ring has a global equation. Its equation is prime when the selected local
ring gives order one and every other local equation is a unit. -/
theorem exists_prime_equation_of_local_divisibility (P : Ideal R) [P.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime P)] (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hDiv : ∀ (Q : Ideal R) [Q.IsPrime],
      IsDiscreteValuationRing (Localization.AtPrime Q) →
        algebraMap R (Localization.AtPrime Q) b ∣ algebraMap R (Localization.AtPrime Q) a)
    (hOne : ∀ e : Localization.AtPrime P, algebraMap R (Localization.AtPrime P) a =
        algebraMap R (Localization.AtPrime P) b * e →
        Ideal.span ({e} : Set (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P))
    (hUnit : ∀ (Q : Ideal R) [Q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime Q) →
      Q ≠ P → ∀ e : Localization.AtPrime Q, algebraMap R (Localization.AtPrime Q) a =
        algebraMap R (Localization.AtPrime Q) b * e → IsUnit e) :
    ∃ e : R, a = b * e ∧ Prime e ∧ Ideal.span ({e} : Set R) = P := by
  obtain ⟨e, he⟩ := dvd_of_dvd_in_discreteValuationLocalizations hb hDiv
  have he₀ : e ≠ 0 := by
    intro h
    exact ha (he.trans (h ▸ mul_zero b))
  have hEq (Q : Ideal R) [Q.IsPrime] : algebraMap R (Localization.AtPrime Q) a =
      algebraMap R (Localization.AtPrime Q) b * algebraMap R (Localization.AtPrime Q) e :=
    (congrArg (algebraMap R (Localization.AtPrime Q)) he).trans (map_mul _ _ _)
  have hOrder := hOne _ (hEq P)
  have hSupport (Q : Ideal R) [Q.IsPrime] (hQ : IsDiscreteValuationRing (Localization.AtPrime Q))
      (hne : Q ≠ P) : e ∉ Q :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q e).mp
      (hUnit Q hQ hne _ (hEq Q))
  have hPrime := prime_of_single_discreteValuationBoundary he₀ P hOrder hSupport
  refine ⟨e, he, hPrime, ?_⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff, ← Localization.AtPrime.comap_maximalIdeal (I := P)]
    exact hOrder ▸ Ideal.subset_span (by simp)
  · intro x hx
    apply Ideal.mem_span_singleton.mpr (dvd_of_dvd_in_discreteValuationLocalizations he₀ ?_)
    intro Q hQ hDVR
    by_cases h : Q = P
    · subst Q
      rw [← Ideal.mem_span_singleton, hOrder, ← Localization.AtPrime.map_eq_maximalIdeal (I := P)]
      exact Ideal.mem_map_of_mem _ hx
    · exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q e).mpr
        (hSupport Q hDVR h)).dvd

end

end EValuesFactorization
