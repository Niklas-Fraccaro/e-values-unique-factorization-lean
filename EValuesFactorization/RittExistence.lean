import EValuesFactorization.RittUnique

/-! The existence part of Ritt factorization follows from a uniform bound on
the lengths of nonsimple factorizations after passage to the full exponent group. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

section MixedProducts

variable {M L : Type*} [CommMonoid M] {simple : L → M → Prop}

/-- Combine the new simple factor with the existing factor on its line, if present. -/
private theorem mixed_mul_simple
    (merge : ∀ l a b, simple l a → simple l b → simple l (a * b))
    {x a : M} {l : L} {s : MixedFactors M L}
    (hs : IsMixedFactorization simple x s) (ha : simple l a) :
    ∃ t, IsMixedFactorization simple (a * x) t := by
  classical
  rcases hs with ⟨hI, hL, hS, hP⟩
  by_cases hline : ∃ p ∈ s.2, p.1 = l
  · obtain ⟨p, hp, hpl⟩ := hline
    have hcons := Multiset.cons_erase hp
    have hrest : ((s.2.erase p).map Prod.fst).Nodup ∧
        l ∉ (s.2.erase p).map Prod.fst := by
      have h := hL
      rw [← hcons, Multiset.map_cons, Multiset.nodup_cons, hpl] at h
      exact ⟨h.2, h.1⟩
    refine ⟨(s.1, (l, a * p.2) ::ₘ s.2.erase p), hI, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons]
      exact Multiset.nodup_cons.mpr ⟨hrest.2, hrest.1⟩
    · intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact merge l a p.2 ha (by simpa only [hpl] using hS p hp)
      · exact hS q (Multiset.mem_of_mem_erase hq)
    · rw [← hcons, Multiset.map_cons, Multiset.prod_cons] at hP
      change s.1.prod * (((l, a * p.2) ::ₘ s.2.erase p).map Prod.snd).prod = a * x
      rw [Multiset.map_cons, Multiset.prod_cons, ← hP]
      change s.1.prod * ((a * p.2) * ((s.2.erase p).map Prod.snd).prod) =
        a * (s.1.prod * (p.2 * ((s.2.erase p).map Prod.snd).prod))
      ac_rfl
  · refine ⟨(s.1, (l, a) ::ₘ s.2), hI, ?_, ?_, ?_⟩
    · rw [Multiset.map_cons]
      refine Multiset.nodup_cons.mpr ⟨?_, hL⟩
      intro h
      obtain ⟨p, hp, hpl⟩ := Multiset.mem_map.mp h
      exact hline ⟨p, hp, hpl⟩
    · intro p hp
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · exact ha
      · exact hS p hp
    · change s.1.prod * (((l, a) ::ₘ s.2).map Prod.snd).prod = a * x
      rw [Multiset.map_cons, Multiset.prod_cons, ← hP]
      change s.1.prod * (a * (s.2.map Prod.snd).prod) = a * (s.1.prod * (s.2.map Prod.snd).prod)
      ac_rfl

private theorem exists_mixed_of_prod
    (merge : ∀ l a b, simple l a → simple l b → simple l (a * b))
    (s : Multiset M) (good : ∀ a ∈ s, Irreducible a ∨ ∃ l, simple l a) :
    ∃ t, IsMixedFactorization simple s.prod t := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨(0, 0), by simp [IsMixedFactorization]⟩
  | cons a s ih =>
    obtain ⟨t, ht⟩ := ih fun b hb => good b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.prod_cons]
    rcases good a (Multiset.mem_cons_self _ _) with ha | ⟨l, ha⟩
    · refine ⟨(a ::ₘ t.1, t.2), ?_, ht.2.1, ht.2.2.1, ?_⟩
      · intro b hb
        rcases Multiset.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact ht.1 b hb
      · change (a ::ₘ t.1).prod * (t.2.map Prod.snd).prod = a * s.prod
        rw [Multiset.prod_cons, mul_assoc, ht.2.2.2]
    · exact mixed_mul_simple merge ht ha

private theorem exists_good_prod_of_each
    (P : M → Prop) (s : Multiset M)
    (h : ∀ a ∈ s, ∃ t : Multiset M, (∀ b ∈ t, P b) ∧ t.prod = a) :
    ∃ t : Multiset M, (∀ b ∈ t, P b) ∧ t.prod = s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨u, hu, hpu⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨v, hv, hpv⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨u + v, fun b hb => (Multiset.mem_add.mp hb).elim (hu b) (hv b), ?_⟩
    rw [Multiset.prod_add, hpu, hpv, Multiset.prod_cons]

/-- A longest factorization into nonunits consists of irreducibles. -/
theorem exists_irreducible_prod_of_length_bound
    (unit_eq_one : ∀ a : M, IsUnit a → a = 1) (x : M) (n : ℕ)
    (bound : ∀ s : Multiset M, (∀ a ∈ s, ¬ IsUnit a) → s.prod = x → s.card ≤ n) :
    ∃ s : Multiset M, (∀ a ∈ s, Irreducible a) ∧ s.prod = x := by
  classical
  by_cases hx : IsUnit x
  · refine ⟨0, ?_, ?_⟩
    · simp
    · simpa only [Multiset.prod_zero] using (unit_eq_one x hx).symm
  let P (m : ℕ) := ∃ s : Multiset M, (∀ a ∈ s, ¬ IsUnit a) ∧ s.prod = x ∧ s.card = m
  have h₁ : P 1 := ⟨{x}, by simpa using hx, by simp, by simp⟩
  have hn : 1 ≤ n := by simpa using bound ({x} : Multiset M) (by simpa using hx) (by simp)
  obtain ⟨s, hs, hprod, hcard⟩ := Nat.findGreatest_spec (P := P) hn h₁
  refine ⟨s, fun a ha => ⟨hs a ha, fun b c he => ?_⟩, hprod⟩
  by_contra! hu
  let t := b ::ₘ c ::ₘ s.erase a
  have ht : ∀ y ∈ t, ¬ IsUnit y := by
    intro y hy
    simp only [t, Multiset.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact hu.1
    · exact hu.2
    · exact hs y (Multiset.mem_of_mem_erase hy)
  have hp : t.prod = x := by
    calc
      t.prod = b * (c * (s.erase a).prod) := by simp only [t, Multiset.prod_cons]
      _ = a * (s.erase a).prod := (mul_assoc _ _ _).symm.trans
        (congrArg (· * (s.erase a).prod) he.symm)
      _ = s.prod := by rw [← Multiset.prod_cons, Multiset.cons_erase ha]
      _ = x := hprod
  have hc : t.card = s.card + 1 := by
    have h := congrArg Multiset.card (Multiset.cons_erase ha)
    simp only [Multiset.card_cons, t] at h ⊢
    omega
  have hm := Nat.le_findGreatest (P := P) (bound t ht hp) (show P t.card from ⟨t, ht, hp, rfl⟩)
  omega

end MixedProducts

/-- The map on nonzero associate classes induced by an injective map of domains. -/
def FactorClasses.map {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    (f : S →+* R) (hinj : Function.Injective f) : FactorClasses S →* FactorClasses R := by
  let m : Associates S →* Associates R :=
    { toFun := Quotient.map f fun _ _ h => Associated.map f h
      map_one' := congrArg Associates.mk (map_one f)
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun a b => congrArg Associates.mk (map_mul f a b) }
  refine
    { toFun := fun x => ⟨m x.val, ?_⟩
      map_one' := Subtype.ext m.map_one
      map_mul' := fun x y => Subtype.ext (m.map_mul x.val y.val) }
  obtain ⟨x, hx, rfl⟩ := x.exists_rep
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (Associates.mk_ne_zero.mpr (fun hz =>
    hx (hinj (hz.trans (map_zero f).symm))))

theorem FactorClasses.map_of {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R]
    (f : S →+* R) (hinj : Function.Injective f) (x : S) (hx : x ≠ 0) :
    FactorClasses.map f hinj (FactorClasses.of x hx) =
      FactorClasses.of (f x) (fun hz => hx (hinj (hz.trans (map_zero f).symm))) :=
  Subtype.ext rfl

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra
local notation "C₀" => FactorClasses B₀
local notation "L₀" => Submodule ℚ k₀

local instance rittExistenceStageAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

local instance rittExistenceExponentialAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

/-- Nonzero associate classes under inclusion of an exponent subgroup. -/
def exponentialStageClassMap (H : AddSubgroup k₀) : FactorClasses (exponentialSubgroupAlgebra H) →* C₀ :=
  FactorClasses.map (exponentialSubgroupToAlgebra H).toRingHom (Subalgebra.inclusion_injective _)

/-- The bounded-length input of Ritt's existence argument, for images of nonsimple
irreducibles of finite exponent lattices. -/
def ExponentialStageFactorBound : Prop :=
  ∀ (H : AddSubgroup k₀), H.FG → ∀ (a : FactorClasses (exponentialSubgroupAlgebra H)),
    Irreducible a → (∀ l : L₀, ¬ SimpleClassOnLine l (exponentialStageClassMap H a)) →
    ∃ n : ℕ, ∀ s : Multiset C₀, (∀ b ∈ s, ¬ IsUnit b) →
      s.prod = exponentialStageClassMap H a → s.card ≤ n

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- Ritt's mixed normal form from the bounded-length theorem on finite lattices. -/
theorem ritt_existsUnique_of_stageFactorBound (bound : ExponentialStageFactorBound) (x : C₀) :
    ∃! s : MixedFactors C₀ L₀, IsMixedFactorization SimpleClassOnLine x s := by
  apply ritt_existsUnique_mixedFactorization
  obtain ⟨r, hr, rfl⟩ := x.exists_rep
  obtain ⟨H, hH, hm⟩ := exists_fg_exponentialSubgroupAlgebra (fun _ : Unit => r)
  let rH : exponentialSubgroupAlgebra H := ⟨r, hm ()⟩
  have hne : rH ≠ 0 :=
    fun hz => hr (Subtype.ext (congrArg (fun y : exponentialSubgroupAlgebra H => (y : ℂ)) hz))
  letI := exponentialSubgroup_factorial exponentialIndependence H hH
  obtain ⟨s, ⟨hs, hprod⟩, _⟩ := FactorClasses.existsUnique_irreducible_factors (FactorClasses.of rH hne)
  let j := exponentialStageClassMap H
  have hj : j (FactorClasses.of rH hne) = FactorClasses.of r hr :=
    FactorClasses.map_of (exponentialSubgroupToAlgebra H).toRingHom _ rH hne
  have hprod' : (s.map j).prod = FactorClasses.of r hr := by
    rw [← map_multiset_prod, hprod]
    exact hj
  let P (a : C₀) : Prop := Irreducible a ∨ ∃ l : L₀, SimpleClassOnLine l a
  have hEach (a : C₀) (ha : a ∈ s.map j) :
      ∃ t : Multiset C₀, (∀ b ∈ t, P b) ∧ t.prod = a := by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    by_cases hsimple : ∃ l, SimpleClassOnLine l (j b)
    · exact ⟨{j b}, by simpa [P] using Or.inr hsimple, by simp⟩
    · obtain ⟨n, hn⟩ := bound H hH b (hs b hb) (fun l hl => hsimple ⟨l, hl⟩)
      obtain ⟨u, hu, hpu⟩ := exists_irreducible_prod_of_length_bound
        (fun c => (FactorClasses.isUnit_iff_eq_one c).mp) (j b) n hn
      exact ⟨u, fun c hc => Or.inl (hu c hc), hpu⟩
  obtain ⟨t, ht, hpt⟩ := exists_good_prod_of_each P _ hEach
  rw [← hprod', ← hpt]
  exact exists_mixed_of_prod (fun _ _ _ h₁ h₂ => h₁.mul h₂) t ht

end

end EValuesFactorization
