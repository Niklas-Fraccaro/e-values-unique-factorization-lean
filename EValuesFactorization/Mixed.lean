import EValuesFactorization.Factorization
import Mathlib.Data.Multiset.Filter

/-! The factorization conclusion of Theorem 2 from the two components of (5). -/

namespace EValuesFactorization

open scoped nonZeroDivisors

/-- An irreducible multiset and a multiset of simple factors labelled by their support lines. -/
abbrev MixedFactors (M Line : Type*) := Multiset M × Multiset (Line × M)

/-- Each simple support appears once, and the two multisets multiply to the given class. -/
def IsMixedFactorization {M Line : Type*} [CommMonoid M]
    (simple : Line → M → Prop) (x : M) (f : MixedFactors M Line) : Prop :=
  (∀ a ∈ f.1, Irreducible a) ∧
    (f.2.map Prod.fst).Nodup ∧
    (∀ p ∈ f.2, simple p.1 p.2) ∧
    f.1.prod * (f.2.map Prod.snd).prod = x

namespace FactorClasses

variable {R : Type*} [CommRing R] [IsDomain R]

theorem isUnit_iff_eq_one (a : FactorClasses R) : IsUnit a ↔ a = 1 :=
  (isUnit_iff_val_eq_one a).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem irreducible_val_iff (a : FactorClasses R) :
    Irreducible a.val ↔ Irreducible a := by
  obtain ⟨r, hr, rfl⟩ := FactorClasses.exists_rep a
  exact Associates.irreducible_mk.trans (irreducible_of_iff hr).symm

/-- A nonzero class in the localization has a unique multiset of irreducible classes. -/
theorem existsUnique_irreducible_factors [UniqueFactorizationMonoid R] (x : FactorClasses R) :
    ∃! s : Multiset (FactorClasses R), (∀ p ∈ s, Irreducible p) ∧ s.prod = x := by
  let incl := (nonZeroDivisors (Associates R)).subtype
  have hx : x.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp x.property
  obtain ⟨t, hp, ht⟩ := UniqueFactorizationMonoid.exists_prime_factors x.val hx
  let lift (p : {a // a ∈ t}) : FactorClasses R :=
    ⟨p.val, mem_nonZeroDivisors_iff_ne_zero.mpr (hp p.val p.property).ne_zero⟩
  let s := t.attach.map lift
  have hs : s.map incl = t := by
    rw [Multiset.map_map]
    exact t.attach_map_val
  have ht' : t.prod = x.val := associated_iff_eq.mp ht
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro p h
    apply (irreducible_val_iff p).mp
    exact (hp p.val (hs ▸ Multiset.mem_map_of_mem incl h)).irreducible
  · apply Subtype.ext
    change incl s.prod = x.val
    rw [map_multiset_prod, hs, ht']
  · intro s' ⟨hs', hprod⟩
    apply Multiset.map_injective (f := incl) Subtype.val_injective
    rw [hs]
    have hp' : ∀ a ∈ s'.map incl, Irreducible a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact (irreducible_val_iff b).mpr (hs' b hb)
    have hprod' : (s'.map incl).prod = t.prod := by
      rw [← map_multiset_prod, hprod, ht']
      rfl
    have hr := UniqueFactorizationMonoid.factors_unique hp' (fun a ha => (hp a ha).irreducible)
      (associated_iff_eq.mpr hprod')
    simpa only [associated_eq_eq, Multiset.rel_eq] using hr

end FactorClasses

section Product

variable {M N Line : Type*} [CommMonoid M] [CommMonoid N]

private noncomputable def leftFactor (a : M × N) : Option M := by
  classical
  exact if a.2 = 1 then some a.1 else none

private noncomputable def rightFactor (a : M × N) : Option N := by
  classical
  exact if a.1 = 1 then some a.2 else none

private def simpleInl (a : Line × M) : Line × (M × N) := (a.1, (a.2, 1))

private def simpleFst (a : Line × (M × N)) : Line × M := (a.1, a.2.1)

private def assemble (s : MixedFactors M Line) (t : Multiset N) :
    MixedFactors (M × N) Line :=
  (s.1.map (MonoidHom.inl M N) + t.map (MonoidHom.inr M N), s.2.map simpleInl)

private theorem reconstruct_irreducibles
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1)
    (s : Multiset (M × N)) (hs : ∀ a ∈ s, Irreducible a) :
    (s.filterMap leftFactor).map (MonoidHom.inl M N) +
      (s.filterMap rightFactor).map (MonoidHom.inr M N) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, Irreducible b := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨m, n⟩ := a
    rcases (irreducible_prod_iff hm hn (m, n)).mp ha with ⟨h, rfl⟩ | ⟨rfl, h⟩
    · have hl : leftFactor ((m : M), (1 : N)) = some m := by simp [leftFactor]
      have hr : rightFactor ((m : M), (1 : N)) = none := by simp [rightFactor, h.ne_one]
      rw [Multiset.filterMap_cons_some _ _ _ hl, Multiset.filterMap_cons_none _ _ hr,
        Multiset.map_cons, Multiset.cons_add, ih hs']
      rfl
    · have hl : leftFactor (((1 : M), n)) = none := by simp [leftFactor, h.ne_one]
      have hr : rightFactor (((1 : M), n)) = some n := by simp [rightFactor]
      rw [Multiset.filterMap_cons_none _ _ hl, Multiset.filterMap_cons_some _ _ _ hr,
        Multiset.map_cons, Multiset.add_cons, ih hs']
      rfl

private theorem left_irreducible
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1)
    {s : Multiset (M × N)} (hs : ∀ a ∈ s, Irreducible a) :
    ∀ b ∈ s.filterMap leftFactor, Irreducible b := by
  intro b hb
  obtain ⟨a, ha, h⟩ := (Multiset.mem_filterMap _ _).mp hb
  rcases (irreducible_prod_iff hm hn a).mp (hs a ha) with ha' | ha'
  · have h' : a.1 = b := by simpa [leftFactor, ha'.2] using h
    exact h' ▸ ha'.1
  · simp [leftFactor, ha'.2.ne_one] at h

private theorem right_irreducible
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1)
    {s : Multiset (M × N)} (hs : ∀ a ∈ s, Irreducible a) :
    ∀ b ∈ s.filterMap rightFactor, Irreducible b := by
  intro b hb
  obtain ⟨a, ha, h⟩ := (Multiset.mem_filterMap _ _).mp hb
  rcases (irreducible_prod_iff hm hn a).mp (hs a ha) with ha' | ha'
  · simp [rightFactor, ha'.1.ne_one] at h
  · have h' : a.2 = b := by simpa [rightFactor, ha'.1] using h
    exact h' ▸ ha'.2

private theorem assemble_prod (s : MixedFactors M Line) (t : Multiset N) :
    (assemble s t).1.prod * ((assemble s t).2.map Prod.snd).prod =
      (s.1.prod * (s.2.map Prod.snd).prod, t.prod) := by
  have h : (s.2.map (simpleInl (N := N))).map Prod.snd =
      (s.2.map Prod.snd).map (MonoidHom.inl M N) := by
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  change (s.1.map (MonoidHom.inl M N) + t.map (MonoidHom.inr M N)).prod *
    ((s.2.map simpleInl).map Prod.snd).prod = _
  rw [h, Multiset.prod_add, ← map_multiset_prod, ← map_multiset_prod, ← map_multiset_prod]
  simp [MonoidHom.inl_apply, MonoidHom.inr_apply]

omit [CommMonoid M] in
private theorem reconstruct_simple (simple : Line → M → Prop) (s : Multiset (Line × (M × N)))
    (hs : ∀ p ∈ s, simple p.1 p.2.1 ∧ p.2.2 = 1) :
    (s.map simpleFst).map simpleInl = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  apply Multiset.map_congr rfl
  intro p hp
  exact Prod.ext rfl (Prod.ext rfl (hs p hp).2.symm)

private theorem existsUnique_mixedFactorization_prod
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1)
    (simple : Line → M → Prop)
    (hM : ∀ x, ∃! s, IsMixedFactorization simple x s)
    (hN : ∀ x : N, ∃! t : Multiset N, (∀ p ∈ t, Irreducible p) ∧ t.prod = x)
    (x : M × N) :
    ∃! f, IsMixedFactorization (fun l a => simple l a.1 ∧ a.2 = 1) x f := by
  obtain ⟨s, ⟨hsI, hsD, hsS, hsP⟩, hsU⟩ := hM x.1
  obtain ⟨t, ⟨htI, htP⟩, htU⟩ := hN x.2
  refine ⟨assemble s t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    apply (irreducible_prod_iff hm hn p).mpr
    change p ∈ s.1.map (MonoidHom.inl M N) + t.map (MonoidHom.inr M N) at hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
      exact Or.inl ⟨hsI a ha, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
      exact Or.inr ⟨rfl, htI a ha⟩
  · change ((s.2.map simpleInl).map (Prod.fst : Line × (M × N) → Line)).Nodup
    rw [Multiset.map_map]
    exact hsD
  · intro p hp
    change p ∈ s.2.map simpleInl at hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨hsS a ha, rfl⟩
  · rw [assemble_prod, hsP, htP]
  · intro f ⟨hfI, hfD, hfS, hfP⟩
    let u : MixedFactors M Line := (f.1.filterMap leftFactor, f.2.map simpleFst)
    let v := f.1.filterMap rightFactor
    have hrec : assemble u v = f :=
      Prod.ext (reconstruct_irreducibles hm hn f.1 hfI) (reconstruct_simple simple f.2 hfS)
    have hprod : (u.1.prod * (u.2.map Prod.snd).prod, v.prod) = x := by
      rw [← assemble_prod, hrec]
      exact hfP
    have hu : IsMixedFactorization simple x.1 u := by
      refine ⟨left_irreducible hm hn hfI, ?_, ?_, congrArg Prod.fst hprod⟩
      · change ((f.2.map simpleFst).map (Prod.fst : Line × M → Line)).Nodup
        rw [Multiset.map_map]
        exact hfD
      · intro p hp
        change p ∈ f.2.map simpleFst at hp
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
        exact (hfS a ha).1
    have hv := htU v ⟨right_irreducible hm hn hfI, congrArg Prod.snd hprod⟩
    exact hrec.symm.trans (congrArg₂ assemble (hsU u hu) hv)

end Product

section Transport

variable {M N Line : Type*} [CommMonoid M] [CommMonoid N]

private def mapMixed (e : M ≃* N) (s : MixedFactors M Line) : MixedFactors N Line :=
  (s.1.map e, s.2.map fun p => (p.1, e p.2))

private theorem mapMixed_symm_mapMixed (e : M ≃* N) (s : MixedFactors M Line) :
    mapMixed e.symm (mapMixed e s) = s := by
  apply Prod.ext
  · change (s.1.map e).map e.symm = _
    rw [Multiset.map_map]
    simp [Function.comp_def, Multiset.map_id']
  · change (s.2.map _).map _ = _
    rw [Multiset.map_map]
    simp [Function.comp_def, Multiset.map_id']

private theorem mapMixed_isMixedFactorization_iff (e : M ≃* N) (simple : Line → N → Prop)
    (x : M) (f : MixedFactors M Line) :
    IsMixedFactorization simple (e x) (mapMixed e f) ↔
      IsMixedFactorization (fun l a => simple l (e a)) x f := by
  have hl : (mapMixed e f).2.map Prod.fst = f.2.map Prod.fst := by
    change (f.2.map _).map _ = _
    rw [Multiset.map_map]
    rfl
  have hr : (mapMixed e f).2.map Prod.snd = (f.2.map Prod.snd).map e := by
    change (f.2.map _).map _ = _
    rw [Multiset.map_map, Multiset.map_map]
    rfl
  have hp : (mapMixed e f).1.prod * ((mapMixed e f).2.map Prod.snd).prod =
      e (f.1.prod * (f.2.map Prod.snd).prod) := by
    rw [hr, ← map_multiset_prod, map_mul]
    change (f.1.map e).prod * _ = _
    rw [← map_multiset_prod]
  have hi : (∀ a ∈ (mapMixed e f).1, Irreducible a) ↔
      (∀ a ∈ f.1, Irreducible a) := by
    change (∀ a ∈ f.1.map e, Irreducible a) ↔ _
    constructor
    · intro h a ha
      exact (MulEquiv.irreducible_iff e).mp (h (e a) (Multiset.mem_map_of_mem e ha))
    · intro h a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact (h b hb).map e
  have hs : (∀ p ∈ (mapMixed e f).2, simple p.1 p.2) ↔
      (∀ p ∈ f.2, simple p.1 (e p.2)) := by
    change (∀ p ∈ f.2.map (fun p => (p.1, e p.2)), simple p.1 p.2) ↔ _
    constructor
    · intro h p hp
      exact h (p.1, e p.2) (Multiset.mem_map_of_mem (fun p => (p.1, e p.2)) hp)
    · intro h p hp
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
      exact h a ha
  unfold IsMixedFactorization
  rw [hl, hp, e.injective.eq_iff, hi, hs]

end Transport

/-- Theorem 2's mixed factorization, conditional on (5), the localized UFD property
and Ritt's normal form in the coefficient ring. A simple class is the inverse
image under (5) of a simple coefficient class paired with the identity. -/
theorem existsUnique_mixedFactorization_of_factorEquiv
    {B E L Line : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
    [CommRing L] [IsDomain L] [UniqueFactorizationMonoid L]
    (e : FactorClasses E ≃* FactorClasses B × FactorClasses L)
    (simple : Line → FactorClasses B → Prop)
    (ritt : ∀ b, ∃! s, IsMixedFactorization simple b s)
    (x : FactorClasses E) :
    ∃! f, IsMixedFactorization (fun l a => simple l (e a).1 ∧ (e a).2 = 1) x f := by
  let simpleProd : Line → (FactorClasses B × FactorClasses L) → Prop :=
    fun l a => simple l a.1 ∧ a.2 = 1
  obtain ⟨s, hs, hu⟩ := existsUnique_mixedFactorization_prod
    (fun a => (FactorClasses.isUnit_iff_eq_one a).mp)
    (fun a => (FactorClasses.isUnit_iff_eq_one a).mp)
    simple ritt FactorClasses.existsUnique_irreducible_factors (e x)
  refine ⟨mapMixed e.symm s, ?_, ?_⟩
  · apply (mapMixed_isMixedFactorization_iff e simpleProd _ _).mp
    have hr := mapMixed_symm_mapMixed e.symm s
    rw [MulEquiv.symm_symm] at hr
    rwa [hr]
  · intro f hf
    have he := hu _ ((mapMixed_isMixedFactorization_iff e simpleProd _ _).mpr hf)
    rw [← mapMixed_symm_mapMixed e f, he]

section ScalarLift

variable {B E L Line : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]
  [CommRing L] [IsDomain L] {f : B →+* E} {j : E →+* L}
  (c : Content f) (loc : ScalarLocalization f j) (hr : ∀ a b : B, f a ∣ f b → a ∣ b)

/-- A nonzero coefficient class has trivial localized class and unchanged content. -/
theorem factorEquiv_scalar {b : B} (hb : b ≠ 0) (hfb : f b ≠ 0) :
    factorEquiv c loc hr (FactorClasses.of (f b) hfb) = (FactorClasses.of b hb, 1) := by
  rw [factorEquiv_of]
  apply Prod.ext <;> apply Subtype.ext
  · exact Associates.mk_eq_mk_iff_associated.mpr (c.scalar hr b)
  · exact Associates.mk_eq_one.mpr (loc.denominator_isUnit b hb)

/-- These are exactly the simple classes lifted from the coefficient ring to the value ring. -/
def liftSimpleClass (f : B →+* E) (simple : Line → FactorClasses B → Prop)
    (l : Line) (x : FactorClasses E) : Prop :=
  ∃ (b : B) (hb : b ≠ 0) (hfb : f b ≠ 0),
    simple l (FactorClasses.of b hb) ∧ FactorClasses.of (f b) hfb = x

private theorem liftSimpleClass_iff (simple : Line → FactorClasses B → Prop)
    (l : Line) (x : FactorClasses E) :
    liftSimpleClass f simple l x ↔ simple l (factorEquiv c loc hr x).1 ∧
      (factorEquiv c loc hr x).2 = 1 := by
  constructor
  · rintro ⟨b, hb, hfb, hs, rfl⟩
    rw [factorEquiv_scalar c loc hr hb hfb]
    exact ⟨hs, rfl⟩
  · rintro ⟨hs, h1⟩
    obtain ⟨b, hb, he⟩ := FactorClasses.exists_rep (factorEquiv c loc hr x).1
    have hfb : f b ≠ 0 := fun h => (loc.denominator_isUnit b hb).ne_zero (by rw [h, map_zero])
    refine ⟨b, hb, hfb, he.symm ▸ hs, (factorEquiv c loc hr).injective ?_⟩
    rw [factorEquiv_scalar c loc hr hb hfb, he]
    exact Prod.ext rfl h1.symm

include c loc hr in
/-- The mixed factorization in the value ring, with its simple factors obtained
from the exponential coefficient ring via the inclusion. -/
theorem existsUnique_mixedFactorization [UniqueFactorizationMonoid L]
    (simple : Line → FactorClasses B → Prop)
    (ritt : ∀ b, ∃! s, IsMixedFactorization simple b s)
    (x : FactorClasses E) :
    ∃! fct, IsMixedFactorization (liftSimpleClass f simple) x fct := by
  have hs : liftSimpleClass f simple =
      fun l x => simple l (factorEquiv c loc hr x).1 ∧ (factorEquiv c loc hr x).2 = 1 := by
    funext l x
    exact propext (liftSimpleClass_iff c loc hr simple l x)
  rw [hs]
  exact existsUnique_mixedFactorization_of_factorEquiv (factorEquiv c loc hr) simple ritt x

end ScalarLift

end EValuesFactorization
