import EValuesFactorization.LatticeFlat
import EValuesFactorization.Mixed
import EValuesFactorization.Ritt

/-! Uniqueness of the mixed Ritt decomposition in the exponential coefficient ring. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

noncomputable section

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local notation "C" => FactorClasses B
local notation "L" => Submodule ℚ k

private def exponentialGCDMonoid : GCDMonoid B := by
  classical
  apply gcdMonoidOfExistsGCD
  intro x y
  let a (i : Bool) : B := if i then y else x
  obtain ⟨d, hd⟩ := exists_exponential_finset_gcd Finset.univ a
  refine ⟨d, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    apply (hd z).mpr
    intro i _
    cases i
    · simpa [a] using hz.1
    · simpa [a] using hz.2
  · intro hz
    exact ⟨by simpa [a] using (hd z).mp hz false (Finset.mem_univ _),
      by simpa [a] using (hd z).mp hz true (Finset.mem_univ _)⟩

private theorem primal_of_gcdMonoid {R : Type*} [CommRing R] [IsDomain R]
    (g : GCDMonoid R) (r : R) : IsPrimal r := by
  letI : Nonempty (GCDMonoid R) := ⟨g⟩
  exact DecompositionMonoid.primal r

private theorem factorClass_isPrimal (c : C) : IsPrimal c := by
  letI : Nonempty (GCDMonoid B) := ⟨exponentialGCDMonoid⟩
  obtain ⟨r, hr, rfl⟩ := c.exists_rep
  intro s t h
  obtain ⟨x, hx, rfl⟩ := s.exists_rep
  obtain ⟨y, hy, rfl⟩ := t.exists_rep
  change FactorClasses.of r hr ∣ FactorClasses.of (x * y) (mul_ne_zero hx hy) at h
  obtain ⟨u, v, hu, hv, huv⟩ :=
    primal_of_gcdMonoid exponentialGCDMonoid r ((FactorClasses.of_dvd_of hr (mul_ne_zero hx hy)).mp h)
  have hu0 := left_ne_zero_of_mul (huv ▸ hr)
  have hv0 := right_ne_zero_of_mul (huv ▸ hr)
  exact ⟨FactorClasses.of u hu0, FactorClasses.of v hv0,
    (FactorClasses.of_dvd_of hu0 hx).mpr hu, (FactorClasses.of_dvd_of hv0 hy).mpr hv,
    Subtype.ext (congrArg Associates.mk huv)⟩

local instance : DecompositionMonoid C where
  primal := factorClass_isPrimal

private theorem simpleClass_relPrime_of_ne {l m : L} {c d : C}
    (hc : SimpleClassOnLine l c) (hd : SimpleClassOnLine m d) (hlm : l ≠ m) :
    IsRelPrime c d := by
  obtain ⟨x, hx, rfl, hsx⟩ := hc
  obtain ⟨y, hy, rfl, hsy⟩ := hd
  intro e hex hey
  obtain ⟨r, hr, rfl⟩ := e.exists_rep
  exact (FactorClasses.isUnit_of_iff hr).mpr
    (hsx.isUnit_common_dvd_of_ne hsy hlm
      ((FactorClasses.of_dvd_of hr hx).mp hex) ((FactorClasses.of_dvd_of hr hy).mp hey))

private theorem simpleClass_relPrime_irreducible {l : L} {c d : C}
    (hc : SimpleClassOnLine l c) (hd : Irreducible d) : IsRelPrime c d := by
  rw [isRelPrime_comm, hd.isRelPrime_iff_not_dvd]
  obtain ⟨x, hx, rfl, hsx⟩ := hc
  obtain ⟨y, hy, rfl⟩ := d.exists_rep
  exact fun h => hsx.not_dvd_of_irreducible ((FactorClasses.irreducible_of_iff hy).mp hd)
    ((FactorClasses.of_dvd_of hy hx).mp h)

private theorem simpleClass_not_isUnit {l : L} {c : C} (hc : SimpleClassOnLine l c) :
    ¬ IsUnit c := by
  obtain ⟨x, hx, rfl, hs⟩ := hc
  exact fun h => hs.2.1 ((FactorClasses.isUnit_of_iff hx).mp h)

private theorem relPrime_multiset_prod {c : C} {ι : Type*} (s : Multiset ι) (f : ι → C)
    (h : ∀ i ∈ s, IsRelPrime c (f i)) : IsRelPrime c (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero, Multiset.prod_zero] using isRelPrime_one_right
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul_right
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

/-- A simple divisor of a mixed product divides its component on the same line. -/
theorem SimpleClassOnLine.dvd_component {l : L} {c x : C} {s : MixedFactors C L}
    (hc : SimpleClassOnLine l c) (hs : IsMixedFactorization SimpleClassOnLine x s) (hd : c ∣ x) :
    ∃ p ∈ s.2, p.1 = l ∧ c ∣ p.2 := by
  classical
  have hir := relPrime_multiset_prod s.1 id (fun a ha => simpleClass_relPrime_irreducible hc (hs.1 a ha))
  rw [Multiset.map_id] at hir
  rw [← hs.2.2.2] at hd
  have hd' := hir.dvd_of_dvd_mul_left hd
  by_cases hline : ∃ p ∈ s.2, p.1 = l
  · obtain ⟨p, hp, hpl⟩ := hline
    have hcons := Multiset.cons_erase hp
    have hlabels := hs.2.1
    rw [← hcons, Multiset.map_cons, Multiset.nodup_cons] at hlabels
    have hrel := relPrime_multiset_prod (s.2.erase p) Prod.snd (fun q hq =>
      simpleClass_relPrime_of_ne hc
        (hs.2.2.1 q (Multiset.mem_of_mem_erase hq)) (fun hle =>
          hlabels.1 (Multiset.mem_map.mpr ⟨q, hq, hle.symm.trans hpl.symm⟩)))
    rw [← hcons, Multiset.map_cons, Multiset.prod_cons] at hd'
    exact ⟨p, hp, hpl, hrel.dvd_of_dvd_mul_right hd'⟩
  · exact False.elim (simpleClass_not_isUnit hc
      ((relPrime_multiset_prod s.2 Prod.snd (fun p hp =>
        simpleClass_relPrime_of_ne hc (hs.2.2.1 p hp)
          (fun heq => hline ⟨p, hp, heq.symm⟩))).isUnit_of_dvd hd'))

private theorem dvd_mixed_of_mem_simple {x : C} {s : MixedFactors C L}
    (hs : IsMixedFactorization SimpleClassOnLine x s) {p : L × C} (hp : p ∈ s.2) : p.2 ∣ x := by
  rw [← hs.2.2.2]
  exact (Multiset.dvd_prod (Multiset.mem_map_of_mem Prod.snd hp)).trans (dvd_mul_left _ _)

private theorem simple_mem_of_mem {x : C} {s t : MixedFactors C L}
    (hs : IsMixedFactorization SimpleClassOnLine x s)
    (ht : IsMixedFactorization SimpleClassOnLine x t) {p : L × C} (hp : p ∈ s.2) : p ∈ t.2 := by
  obtain ⟨q, hq, hql, hpd⟩ := (hs.2.2.1 p hp).dvd_component ht (dvd_mixed_of_mem_simple hs hp)
  obtain ⟨r, hr, hrl, hqd⟩ := (ht.2.2.1 q hq).dvd_component hs (dvd_mixed_of_mem_simple ht hq)
  have hrp : r = p := Multiset.inj_on_of_nodup_map hs.2.1 r hr p hp (hrl.trans hql)
  rw [hrp] at hqd
  let val := (nonZeroDivisors (Associates B)).subtype
  have heq : p.2 = q.2 := Subtype.ext
    (le_antisymm (map_dvd val hpd) (map_dvd val hqd))
  exact (Prod.ext hql.symm heq).symm ▸ hq

private theorem factorClass_mul_right_cancel {R : Type*} [CommRing R] [IsDomain R]
    {a b c : FactorClasses R} (h : a * c = b * c) : a = b := by
  apply Subtype.ext
  apply mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.property)
  simpa only [mul_comm] using congrArg (fun z : FactorClasses R => (z : Associates R)) h

private theorem factorClass_irreducible_factors_unique {R : Type*} [CommRing R] [IsDomain R]
    (hprime : ∀ a : R, Irreducible a → Prime a)
    {s t : Multiset (FactorClasses R)} (hs : ∀ a ∈ s, Irreducible a)
    (ht : ∀ a ∈ t, Irreducible a) (hprod : s.prod = t.prod) : s = t := by
  let val := (nonZeroDivisors (Associates R)).subtype
  apply Multiset.map_injective (f := val) Subtype.val_injective
  have hmap (f : Multiset (FactorClasses R)) (hf : ∀ a ∈ f, Irreducible a) :
      ∀ a ∈ f.map val, Prime a := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨r, hr, rfl⟩ := FactorClasses.exists_rep c
    exact Associates.prime_mk.mpr (hprime _ ((FactorClasses.irreducible_of_iff hr).mp (hf _ hc)))
  have heq : (s.map val).prod = (t.map val).prod := by
    rw [← map_multiset_prod, ← map_multiset_prod, hprod]
  have hrel : Multiset.Rel Associated (s.map val) (t.map val) :=
    prime_factors_unique (hmap _ hs) (hmap _ ht) (associated_iff_eq.mpr heq)
  simpa only [associated_eq_eq, Multiset.rel_eq] using hrel

/-- Any two mixed Ritt decompositions of a nonzero associate class coincide. -/
theorem ritt_mixedFactorization_unique {x : C} {s t : MixedFactors C L}
    (hs : IsMixedFactorization SimpleClassOnLine x s)
    (ht : IsMixedFactorization SimpleClassOnLine x t) : s = t := by
  have hsimple : s.2 = t.2 :=
    (Multiset.Nodup.ext (hs.2.1.of_map _) (ht.2.1.of_map _)).mpr
      (fun p => ⟨simple_mem_of_mem hs ht, simple_mem_of_mem ht hs⟩)
  have hprod := hs.2.2.2.trans ht.2.2.2.symm
  rw [← hsimple] at hprod
  exact Prod.ext (factorClass_irreducible_factors_unique (fun _ => prime_of_irreducible_in_exponentialAlgebra)
    hs.1 ht.1 (factorClass_mul_right_cancel hprod)) hsimple

/-- Existence of a mixed Ritt decomposition suffices for unique existence. -/
theorem ritt_existsUnique_mixedFactorization {x : C}
    (h : ∃ s : MixedFactors C L, IsMixedFactorization SimpleClassOnLine x s) :
    ∃! s : MixedFactors C L, IsMixedFactorization SimpleClassOnLine x s := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs, fun _ ht => ritt_mixedFactorization_unique ht hs⟩

end

end EValuesFactorization
