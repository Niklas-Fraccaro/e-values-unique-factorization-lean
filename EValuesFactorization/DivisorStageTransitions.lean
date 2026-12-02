import EValuesFactorization.FractionDivisorGroup
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Finsupp.Ext

/-! Divisor transitions and split free complements in the factorial stages of Lemma 13. -/

noncomputable section

open scoped nonZeroDivisors

namespace EValuesFactorization

section Transition

variable {R S F G : Type*}
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [Field G] [Algebra S G] [IsFractionRing S G]
  (f : R →+* S) (j : F →+* G)
  (hc : ∀ x, j (algebraMap R F x) = algebraMap S G (f x))

local notation "j₁" => MonoidHom.toAdditive (Units.map j.toMonoidHom)

include hc in
private theorem fractionDivisorTransition_ker_le :
    (fractionDivisor R F).ker ≤ ((fractionDivisor S G).comp j₁).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx ⊢
  obtain ⟨v, hv⟩ := (fractionDivisor_eq_zero_iff R F (Additive.toMul x)).mp hx
  apply (fractionDivisor_eq_zero_iff S G (Additive.toMul (j₁ x))).mpr
  refine ⟨Units.map f.toMonoidHom v, Units.ext ?_⟩
  change algebraMap S G (f (v : R)) = j ((Additive.toMul x : Fˣ) : F)
  rw [← hc]
  exact congrArg (fun w : Fˣ => j (w : F)) hv

local notation "e" => QuotientAddGroup.quotientKerEquivOfSurjective
  (fractionDivisor R F) (fractionDivisor_surjective R F)

/-- The transition on divisor groups induced by an extension of domains and their fraction
fields. An old prime can split, acquire multiplicity, or become a unit. -/
def fractionDivisorTransition : (PrimeAssociates R →₀ ℤ) →+ (PrimeAssociates S →₀ ℤ) :=
  (QuotientAddGroup.lift (fractionDivisor R F).ker ((fractionDivisor S G).comp j₁)
    (fractionDivisorTransition_ker_le f j hc)).comp ((e).symm.toAddMonoidHom)

@[simp] theorem fractionDivisorTransition_apply_fractionDivisor (x : Additive Fˣ) :
    fractionDivisorTransition f j hc (fractionDivisor R F x) =
      fractionDivisor S G (j₁ x) := by
  have he : e (QuotientAddGroup.mk x) = fractionDivisor R F x := rfl
  change QuotientAddGroup.lift (fractionDivisor R F).ker ((fractionDivisor S G).comp j₁)
      (fractionDivisorTransition_ker_le f j hc) ((e).symm (fractionDivisor R F x)) = _
  rw [← he, AddEquiv.symm_apply_apply]
  rfl

/-- Naturality determines a divisor transition uniquely. -/
theorem fractionDivisorTransition_unique
    (t : (PrimeAssociates R →₀ ℤ) →+ (PrimeAssociates S →₀ ℤ))
    (ht : ∀ x, t (fractionDivisor R F x) = fractionDivisor S G (j₁ x)) :
    t = fractionDivisorTransition f j hc := by
  apply AddMonoidHom.ext
  intro d
  obtain ⟨x, rfl⟩ := fractionDivisor_surjective R F d
  rw [ht, fractionDivisorTransition_apply_fractionDivisor]

/-- The image of a prime basis vector is exactly the divisor of its image in the later stage. -/
theorem fractionDivisorTransition_single {p : R} (hp : Irreducible p) :
    fractionDivisorTransition f j hc
        (Finsupp.single ⟨Associates.mk p, Associates.irreducible_mk.mpr hp⟩ 1) =
      integralPrincipalDivisor (f p) := by
  have hp' : f p ≠ 0 := by
    intro hz
    apply hp.ne_zero
    apply IsFractionRing.injective R F
    apply j.injective
    rw [hc, hz, map_zero, map_zero, map_zero]
  let a : nonZeroDivisors R := ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero⟩
  let b : nonZeroDivisors S := ⟨f p, mem_nonZeroDivisors_iff_ne_zero.mpr hp'⟩
  let x := Additive.ofMul (fractionUnitOfNonzero R F a)
  have hx : fractionDivisor R F x =
      Finsupp.single ⟨Associates.mk p, Associates.irreducible_mk.mpr hp⟩ 1 := by
    rw [fractionDivisor_ofNonzero]
    exact integralPrincipalDivisor_of_irreducible hp
  have hm : j₁ x = Additive.ofMul (fractionUnitOfNonzero S G b) :=
    Units.ext (hc p)
  rw [← hx, fractionDivisorTransition_apply_fractionDivisor, hm, fractionDivisor_ofNonzero]

end Transition


section Split

variable {I J : Type*}

/-- Disjoint nonempty supports with unit coefficients allow a coordinate projection that
retracts the transition on free divisor groups. -/
theorem exists_finsupp_retraction_of_disjoint_unit_coefficients [DecidableEq J]
    (t : (I →₀ ℤ) →+ (J →₀ ℤ)) (s : I → Finset J)
    (hne : ∀ i, (s i).Nonempty) (hdisj : Pairwise fun i j => Disjoint (s i) (s j))
    (hcoeff : ∀ i j, t (Finsupp.single i 1) j = if j ∈ s i then 1 else 0) :
    ∃ pick : I ↪ J, (∀ i, pick i ∈ s i) ∧
      (Finsupp.comapDomain.addMonoidHom pick.injective).comp t =
        AddMonoidHom.id (I →₀ ℤ) := by
  classical
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    exact (Finset.disjoint_left.mp (hdisj hne')) (hf i) (hij.symm ▸ hf j)
  let pick : I ↪ J := ⟨f, hinj⟩
  let r : (J →₀ ℤ) →+ (I →₀ ℤ) := Finsupp.comapDomain.addMonoidHom pick.injective
  have hsingle (i : I) : r (t (Finsupp.single i 1)) = Finsupp.single i 1 := by
    ext j
    change t (Finsupp.single i 1) (f j) = Finsupp.single i (1 : ℤ) j
    rw [hcoeff]
    by_cases hij : i = j
    · subst j
      simp [hf i]
    · have hnot : f j ∉ s i := fun h => (Finset.disjoint_left.mp (hdisj hij)) h (hf j)
      simp [Finsupp.single_apply, hnot, hij]
  refine ⟨pick, hf, ?_⟩
  apply Finsupp.addHom_ext
  intro i z
  change r (t (Finsupp.single i z)) = Finsupp.single i z
  have hz : Finsupp.single i z = z • Finsupp.single i (1 : ℤ) := by
    rw [Finsupp.smul_single]
    simp
  rw [hz, map_zsmul, map_zsmul, hsingle]

/-- A transition retracted by coordinate projection has a free complement on the unselected
coordinates. This equivalence sends the first summand by the given transition. -/
def finsuppSplitComplementEquiv (t : (I →₀ ℤ) →+ (J →₀ ℤ)) (pick : I ↪ J)
    (hr : (Finsupp.comapDomain.addMonoidHom pick.injective).comp t =
      AddMonoidHom.id (I →₀ ℤ)) :
    ((I →₀ ℤ) × ({j : J // j ∉ Set.range pick} →₀ ℤ)) ≃+ (J →₀ ℤ) := by
  let C := {j : J // j ∉ Set.range pick}
  let inc : C ↪ J := Function.Embedding.subtype _
  let r : (J →₀ ℤ) →+ (I →₀ ℤ) := Finsupp.comapDomain.addMonoidHom pick.injective
  let e : (C →₀ ℤ) →+ (J →₀ ℤ) := Finsupp.embDomain.addMonoidHom inc
  let g : ((I →₀ ℤ) × (C →₀ ℤ)) →+ (J →₀ ℤ) :=
    t.comp (AddMonoidHom.fst _ _) + e.comp (AddMonoidHom.snd _ _)
  have hr' (x : I →₀ ℤ) : r (t x) = x := DFunLike.congr_fun hr x
  have he (z : C →₀ ℤ) : r (e z) = 0 := by
    ext i
    change Finsupp.embDomain inc z (pick i) = 0
    apply Finsupp.embDomain_notin_range
    rintro ⟨j, hj⟩
    exact j.property ⟨i, hj.symm⟩
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    change t x.1 + e x.2 = t y.1 + e y.2 at h
    have hfst : x.1 = y.1 := by
      have hh := congrArg (fun z : J →₀ ℤ => r z) h
      simpa only [map_add, hr', he, add_zero] using hh
    rw [hfst] at h
    have hsnd : x.2 = y.2 := (Finsupp.embDomain_injective inc) (add_left_cancel h)
    exact Prod.ext hfst hsnd
  · intro x
    let d := x - t (r x)
    have hd : ↑d.support ⊆ Set.range inc := by
      intro j hj
      refine ⟨⟨j, ?_⟩, rfl⟩
      rintro ⟨i, rfl⟩
      have hz := congrArg (fun a : I →₀ ℤ => a i) (hr' (r x))
      change (t (r x)) (pick i) = x (pick i) at hz
      apply Finsupp.mem_support_iff.mp hj
      change x (pick i) - t (r x) (pick i) = 0
      rw [hz, sub_self]
    refine ⟨(r x, Finsupp.comapDomain inc d inc.injective.injOn), ?_⟩
    change t (r x) + Finsupp.embDomain inc
      (Finsupp.comapDomain inc d inc.injective.injOn) = x
    rw [Finsupp.embDomain_comapDomain hd]
    change t (r x) + (x - t (r x)) = x
    rw [add_comm, sub_add_cancel]

@[simp] theorem finsuppSplitComplementEquiv_inl (t : (I →₀ ℤ) →+ (J →₀ ℤ)) (pick : I ↪ J)
    (hr : (Finsupp.comapDomain.addMonoidHom pick.injective).comp t =
      AddMonoidHom.id (I →₀ ℤ)) (x : I →₀ ℤ) :
    finsuppSplitComplementEquiv t pick hr (x, 0) = t x := by
  change t x + Finsupp.embDomain (Function.Embedding.subtype _) 0 = t x
  rw [Finsupp.embDomain_zero, add_zero]

end Split

section Squarefree

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private theorem integralPrincipalDivisor_count [DecidableEq (PrimeAssociates R)]
    (a : R) (q : PrimeAssociates R) :
    integralPrincipalDivisor a q = ((Associates.factors' a).count q : ℤ) := by
  let countWith (eq : DecidableEq (PrimeAssociates R)) :=
    @Multiset.count (PrimeAssociates R) eq q (Associates.factors' a)
  have h (d e : DecidableEq (PrimeAssociates R)) : countWith d = countWith e :=
    congrArg countWith (Subsingleton.elim d e)
  exact congrArg Int.ofNat (h _ _)

theorem integralPrincipalDivisor_coordinate_ne_zero_iff_dvd {a p : R}
    (ha : a ≠ 0) (hp : Irreducible p) :
    integralPrincipalDivisor a ⟨Associates.mk p, Associates.irreducible_mk.mpr hp⟩ ≠ 0 ↔ p ∣ a := by
  classical
  rw [integralPrincipalDivisor_count, Nat.cast_ne_zero, Multiset.count_ne_zero,
    Associates.mem_factors'_iff_dvd ha hp]

theorem integralPrincipalDivisor_coordinate_eq_one_of_squarefree {a : R}
    (ha : Squarefree a) (q : PrimeAssociates R) (hq : integralPrincipalDivisor a q ≠ 0) :
    integralPrincipalDivisor a q = 1 := by
  classical
  have hcount : (Associates.factors' a).count q ≤ 1 := by
    by_contra h
    have hle : Multiset.replicate 2 q ≤ Associates.factors' a :=
      Multiset.le_count_iff_replicate_le.mp (Nat.lt_of_not_ge h)
    obtain ⟨p, hp⟩ := Associates.mk_surjective q.val
    have hp' : Irreducible p := Associates.irreducible_mk.mp (hp.symm ▸ q.property)
    have hf : (Associates.mk p ^ 2).factors ≤ (Associates.mk a).factors := by
      rw [Associates.factors_mk a ha.ne_zero, hp, Associates.factors_prime_pow q.property 2]
      exact WithTop.coe_le_coe.mpr hle
    have hd : p ^ 2 ∣ a := Associates.mk_le_mk_iff_dvd.mp (by
      simpa only [Associates.mk_pow] using Associates.factors_le.mp hf)
    rw [pow_two] at hd
    exact hp'.not_isUnit (ha p hd)
  have hne : (Associates.factors' a).count q ≠ 0 := by
    intro hz
    exact hq ((integralPrincipalDivisor_count a q).trans (congrArg Int.ofNat hz))
  have he := Nat.le_antisymm hcount (Nat.one_le_iff_ne_zero.mpr hne)
  exact (integralPrincipalDivisor_count a q).trans (congrArg Int.ofNat he)

end Squarefree

section FactorizationSplit

variable {R S F G : Type*}
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S]
  [Field F] [Algebra R F] [IsFractionRing R F]
  [Field G] [Algebra S G] [IsFractionRing S G]
  (f : R →+* S) (j : F →+* G)
  (hc : ∀ x, j (algebraMap R F x) = algebraMap S G (f x))

/-- The factorization criterion for a split divisor transition. It permits prime splitting
and uses the three conditions on nonunits, squarefreeness, and contraction from Lemma 13. -/
theorem exists_fractionDivisorTransition_freeComplement
    (hnonunit : ∀ a : R, Irreducible a → ¬ IsUnit (f a))
    (hsquarefree : ∀ a : R, Irreducible a → Squarefree (f a))
    (hcommon : ∀ {a b : R} {p : S}, Irreducible a → Irreducible b → Irreducible p →
      p ∣ f a → p ∣ f b → Associated a b) :
    ∃ (pick : PrimeAssociates R ↪ PrimeAssociates S)
      (e : ((PrimeAssociates R →₀ ℤ) ×
        ({p : PrimeAssociates S // p ∉ Set.range pick} →₀ ℤ)) ≃+ (PrimeAssociates S →₀ ℤ)),
      ∀ d, e (d, 0) = fractionDivisorTransition f j hc d := by
  classical
  choose r hr using fun p : PrimeAssociates R => Associates.mk_surjective p.val
  have hirr (p : PrimeAssociates R) : Irreducible (r p) :=
    Associates.irreducible_mk.mp ((hr p).symm ▸ p.property)
  let d (p : PrimeAssociates R) := integralPrincipalDivisor (f (r p))
  let t := fractionDivisorTransition f j hc
  have ht (p : PrimeAssociates R) : t (Finsupp.single p 1) = d p := by
    have hp : (⟨Associates.mk (r p), Associates.irreducible_mk.mpr (hirr p)⟩ :
        PrimeAssociates R) = p := Subtype.ext (hr p)
    calc
      _ = t (Finsupp.single
        ⟨Associates.mk (r p), Associates.irreducible_mk.mpr (hirr p)⟩ 1) := by rw [hp]
      _ = _ := fractionDivisorTransition_single f j hc (hirr p)
  have hne (p : PrimeAssociates R) : (d p).support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro hp
    have h := associated_of_integralPrincipalDivisor_eq (hsquarefree _ (hirr p)).ne_zero
      one_ne_zero (hp.trans (integralPrincipalDivisor_of_isUnit isUnit_one).symm)
    exact hnonunit _ (hirr p) (Associates.mk_eq_one.mp
      ((Associates.mk_eq_mk_iff_associated.mpr h).trans Associates.mk_one))
  have hd : Pairwise fun p q => Disjoint (d p).support (d q).support := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro c hpc hqc
    obtain ⟨b, hb⟩ := Associates.mk_surjective c.val
    have hb' : Irreducible b := Associates.irreducible_mk.mp (hb.symm ▸ c.property)
    have he : (⟨Associates.mk b, Associates.irreducible_mk.mpr hb'⟩ :
        PrimeAssociates S) = c := Subtype.ext hb
    have hp : b ∣ f (r p) := (integralPrincipalDivisor_coordinate_ne_zero_iff_dvd
      (hsquarefree _ (hirr p)).ne_zero hb').mp (by
        rw [he]
        exact Finsupp.mem_support_iff.mp hpc)
    have hq : b ∣ f (r q) := (integralPrincipalDivisor_coordinate_ne_zero_iff_dvd
      (hsquarefree _ (hirr q)).ne_zero hb').mp (by
        rw [he]
        exact Finsupp.mem_support_iff.mp hqc)
    exact hpq (Subtype.ext ((hr p).symm.trans
      ((Associates.mk_eq_mk_iff_associated.mpr (hcommon (hirr p) (hirr q) hb' hp hq)).trans
        (hr q))))
  have hcoeff (p : PrimeAssociates R) (q : PrimeAssociates S) :
      t (Finsupp.single p 1) q = if q ∈ (d p).support then 1 else 0 := by
    rw [ht]
    by_cases h : q ∈ (d p).support
    · rw [if_pos h]
      exact integralPrincipalDivisor_coordinate_eq_one_of_squarefree
        (hsquarefree _ (hirr p)) q (Finsupp.mem_support_iff.mp h)
    · rw [if_neg h]
      exact Finsupp.not_mem_support_iff.mp h
  obtain ⟨pick, _, hretract⟩ := exists_finsupp_retraction_of_disjoint_unit_coefficients t
    (fun p => (d p).support) hne hd hcoeff
  exact ⟨pick, finsuppSplitComplementEquiv t pick hretract,
    finsuppSplitComplementEquiv_inl t pick hretract⟩

end FactorizationSplit
end EValuesFactorization
