import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.LocalizedFactorial
import EValuesFactorization.TensorStages
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Nagata's criterion for a factorial localization with prime boundary elements. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

noncomputable section

section PrimeProducts

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem split_prime_product (s : Multiset R) (hs : ∀ p ∈ s, Prime p)
    {x a b : R} (h : x * s.prod = a * b) :
    ∃ a' b' u v : R, a = a' * u ∧ b = b' * v ∧ x = a' * b' ∧ u * v = s.prod := by
  induction s using Multiset.induction_on generalizing a b with
  | empty =>
    exact ⟨a, b, 1, 1, (mul_one a).symm, (mul_one b).symm, by simpa using h, by simp⟩
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self _ _)
    have hs' (q : R) (hq : q ∈ s) := hs q (Multiset.mem_cons_of_mem hq)
    have hd : p ∣ a * b := ⟨x * s.prod, by rw [← h, Multiset.prod_cons]; ac_rfl⟩
    rcases hp.dvd_mul.mp hd with hp' | hp'
    · obtain ⟨a₀, ha⟩ := hp'
      have h' : x * s.prod = a₀ * b := mul_left_cancel₀ hp.ne_zero <| calc
        p * (x * s.prod) = x * (p ::ₘ s).prod := by rw [Multiset.prod_cons]; ac_rfl
        _ = a * b := h
        _ = p * (a₀ * b) := by rw [ha, mul_assoc]
      obtain ⟨a', b', u, v, ha', hb', hx, huv⟩ := ih hs' h'
      refine ⟨a', b', p * u, v, ?_, hb', hx, ?_⟩
      · rw [ha, ha']; ac_rfl
      · rw [mul_assoc, huv, Multiset.prod_cons]
    · obtain ⟨b₀, hb⟩ := hp'
      have h' : x * s.prod = a * b₀ := mul_left_cancel₀ hp.ne_zero <| calc
        p * (x * s.prod) = x * (p ::ₘ s).prod := by rw [Multiset.prod_cons]; ac_rfl
        _ = a * b := h
        _ = p * (a * b₀) := by rw [hb]; ac_rfl
      obtain ⟨a', b', u, v, ha', hb', hx, huv⟩ := ih hs' h'
      refine ⟨a', b', u, p * v, ha', ?_, hx, ?_⟩
      · rw [hb, hb']; ac_rfl
      · rw [show u * (p * v) = p * (u * v) by ac_rfl, huv, Multiset.prod_cons]

private theorem dvd_of_dvd_mul_prime_product (s : Multiset R) {x z : R}
    (hs : ∀ p ∈ s, Prime p ∧ ¬ p ∣ x) (hd : x ∣ z * s.prod) : x ∣ z := by
  induction s using Multiset.induction_on with
  | empty => simpa using hd
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self _ _)
    obtain ⟨q, hq⟩ := hd
    have hpd : p ∣ x * q := ⟨z * s.prod, by rw [← hq, Multiset.prod_cons]; ac_rfl⟩
    obtain ⟨b, hb⟩ := (hp.1.dvd_mul.mp hpd).resolve_left hp.2
    apply ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    refine ⟨b, mul_left_cancel₀ hp.1.ne_zero ?_⟩
    calc
      p * (z * s.prod) = z * (p ::ₘ s).prod := by rw [Multiset.prod_cons]; ac_rfl
      _ = x * q := hq
      _ = p * (x * b) := by rw [hb]; ac_rfl

end PrimeProducts

section Localization

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
  (M : Submonoid R) [IsLocalization M S] (P : Set R) (hP : ∀ p ∈ P, Prime p)
  (hM : M ≤ Submonoid.closure P)

include hP hM in
private theorem primeBoundary_localization_injective : Function.Injective (algebraMap R S) := by
  apply IsLocalization.injective (M := M) S
  intro a ha
  obtain ⟨s, hs, rfl⟩ := Submonoid.exists_multiset_of_mem_closure (hM ha)
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    (Multiset.prod_ne_zero fun h => (hP 0 (hs 0 h)).ne_zero rfl)

include hP hM in
private theorem dvd_of_dvd_map_avoiding_primeBoundary {x z : R} (hx : ∀ p ∈ P, ¬ p ∣ x)
    (h : algebraMap R S x ∣ algebraMap R S z) : x ∣ z := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj M q
  have hd : x ∣ z * (m : R) := ⟨a, primeBoundary_localization_injective (S := S) M P hP hM (by
    rw [map_mul, map_mul, hq, mul_assoc, hm])⟩
  obtain ⟨s, hs, hprod⟩ := Submonoid.exists_multiset_of_mem_closure (hM m.property)
  exact dvd_of_dvd_mul_prime_product s (fun p hp => ⟨hP p (hs p hp), hx p (hs p hp)⟩)
    (hprod.symm ▸ hd)

include hP hM in
private theorem irreducible_map_avoiding_primeBoundary {x : R} (hir : Irreducible x)
    (hx : ∀ p ∈ P, ¬ p ∣ x) : Irreducible (algebraMap R S x) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨m, hm, hmd⟩ := (IsLocalization.algebraMap_isUnit_iff (M := M)).mp h
    obtain ⟨s, hs, hprod⟩ := Submonoid.exists_multiset_of_mem_closure (hM hm)
    apply hir.not_isUnit
    apply isUnit_iff_dvd_one.mpr
    apply dvd_of_dvd_mul_prime_product s (fun p hp => ⟨hP p (hs p hp), hx p (hs p hp)⟩)
    simpa only [one_mul, hprod] using hmd
  · intro y z hyz
    obtain ⟨a, b, m, ha, hb⟩ := IsLocalization.surj₂ (M := M) S y z
    let d : M := m * m
    have hclear : x * (d : R) = a * b := primeBoundary_localization_injective (S := S) M P hP hM <| by
      change algebraMap R S (x * ((m : R) * (m : R))) = algebraMap R S (a * b)
      rw [map_mul, map_mul, map_mul, hyz, ← ha, ← hb]
      ac_rfl
    obtain ⟨s, hs, hprod⟩ := Submonoid.exists_multiset_of_mem_closure (hM d.property)
    obtain ⟨a', b', u, v, ha', hb', hx', huv⟩ :=
      split_prime_product s (fun p hp => hP p (hs p hp)) (hprod.symm ▸ hclear)
    have huv' : IsUnit (algebraMap R S u * algebraMap R S v) := by
      rw [← map_mul, huv, hprod]
      exact IsLocalization.map_units S d
    rcases hir.isUnit_or_isUnit hx' with hua | hub
    · left
      apply isUnit_of_mul_isUnit_left (y := algebraMap R S m)
      rw [ha, ha', map_mul]
      exact (hua.map (algebraMap R S)).mul (isUnit_of_mul_isUnit_left huv')
    · right
      apply isUnit_of_mul_isUnit_left (y := algebraMap R S m)
      rw [hb, hb', map_mul]
      exact (hub.map (algebraMap R S)).mul (isUnit_of_mul_isUnit_right huv')

include hP hM in
/-- Nagata's criterion. An ACCP domain is factorial if its localization at a
submonoid generated by prime elements is factorial. -/
theorem uniqueFactorizationMonoid_of_localization_primeBoundary
    [WfDvdMonoid R] [IsDomain S] [UniqueFactorizationMonoid S] : UniqueFactorizationMonoid R := by
  classical
  refine { (inferInstance : WfDvdMonoid R) with irreducible_iff_prime := ?_ }
  intro x
  refine ⟨fun hir => ?_, Prime.irreducible⟩
  by_cases hex : ∃ p ∈ P, p ∣ x
  · obtain ⟨p, hp, hpx⟩ := hex
    exact ((hP p hp).irreducible.associated_of_dvd hir hpx).prime_iff.mp (hP p hp)
  · have hx (p : R) (hp : p ∈ P) : ¬ p ∣ x := fun h => hex ⟨p, hp, h⟩
    have h := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_map_avoiding_primeBoundary (S := S) M P hP hM hir hx)
    refine ⟨hir.ne_zero, hir.not_isUnit, fun a b hab => ?_⟩
    have hab' := map_dvd (algebraMap R S) hab
    rw [map_mul] at hab'
    exact (h.dvd_mul.mp hab').imp
      (dvd_of_dvd_map_avoiding_primeBoundary M P hP hM hx)
      (dvd_of_dvd_map_avoiding_primeBoundary M P hP hM hx)

end Localization

section BigCell

variable {F R S : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Algebra.FiniteType F R] [CommRing S] [Algebra R S]

/-- A finite-type coordinate algebra with a polynomial localization as its big
cell is factorial when the finitely many boundary equations are prime. -/
theorem uniqueFactorizationMonoid_of_primeBoundary_bigCell
    (boundary : Multiset R) [IsLocalization.Away boundary.prod S]
    (hboundary : ∀ p ∈ boundary, p ≠ 0 ∧ (Ideal.span ({p} : Set R)).IsPrime)
    {ι : Type*} (U : Submonoid (MvPolynomial ι F)) (hU : U ≤ (MvPolynomial ι F)⁰)
    (e : S ≃+* Localization U) : UniqueFactorizationMonoid R := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing F R
  letI : IsDomain (Localization U) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hU
  letI : IsDomain S := Function.Injective.isDomain e.toRingHom e.injective
  letI : UniqueFactorizationMonoid (Localization U) :=
    uniqueFactorizationMonoid_of_isLocalization U
  letI : UniqueFactorizationMonoid S :=
    e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let P : Set R := {p | p ∈ boundary}
  have hp (p : R) (h : p ∈ P) : Prime p :=
    (Ideal.span_singleton_prime (hboundary p h).1).mp (hboundary p h).2
  have hb : boundary.prod ∈ Submonoid.closure P :=
    (Submonoid.closure P).multiset_prod_mem boundary (fun _ h => Submonoid.subset_closure h)
  apply uniqueFactorizationMonoid_of_localization_primeBoundary (S := S)
    (Submonoid.powers boundary.prod) P hp
  rintro _ ⟨n, rfl⟩
  exact (Submonoid.closure P).pow_mem hb n

end BigCell

section TensorBigCell

open scoped TensorProduct

universe u

variable {k K A : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [CommRing A] [Algebra k A]

local instance tensorBigCell_isDomain [IsDomain A] : IsDomain (K ⊗[k] A) :=
  tensorProduct_isDomain_of_isAlgClosed

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
/-- A prime boundary equation over the algebraically closed constants stays
prime after extending the coefficient field. -/
theorem prime_tensorStage_boundary {p : A} (hp : Prime p) :
    Prime (Algebra.TensorProduct.includeRight (R := k) (A := K) p) := by
  have h : Prime (algebraMap A (A ⊗[k] K) p) :=
    prime_tensorProduct_of_field_baseChange
      (fun L _ _ => tensorProduct_isDomain_of_isAlgClosed (k := k) (A := L) (C := K)) hp
  let e := Algebra.TensorProduct.comm k A K
  have he := (MulEquiv.prime_iff e.toRingEquiv).mpr h
  change Prime (Algebra.TensorProduct.includeRight (R := k) (A := K) p) at he
  exact he

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
/-- A big-cell chart after extension of the coefficient field suffices for
factoriality when the boundary is already prime over the constants. -/
theorem uniqueFactorizationMonoid_tensorStage_of_primeBoundary_bigCell
    [IsDomain A] [Algebra.FiniteType k A]
    {S : Type u} [CommRing S] [Algebra (K ⊗[k] A) S]
    (boundary : Multiset A)
    [IsLocalization.Away
      (boundary.map (Algebra.TensorProduct.includeRight (R := k) (A := K))).prod S]
    (hp : ∀ p ∈ boundary, Prime p)
    {ι : Type u} (U : Submonoid (MvPolynomial ι K)) (hU : U ≤ (MvPolynomial ι K)⁰)
    (e : S ≃+* Localization U) : UniqueFactorizationMonoid (K ⊗[k] A) := by
  let j : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
  apply uniqueFactorizationMonoid_of_primeBoundary_bigCell (F := K) (boundary.map j) _ U hU e
  intro q hq
  obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.mp hq
  have h := prime_tensorStage_boundary (k := k) (K := K) (hp p hp')
  exact ⟨h.ne_zero, (Ideal.span_singleton_prime h.ne_zero).mpr h⟩

end TensorBigCell


end

end EValuesFactorization
