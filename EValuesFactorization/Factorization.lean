import EValuesFactorization.Content
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Group.Prod

/-! Transfer divisibility and primality across the product of factor monoids in (5). -/

namespace EValuesFactorization

namespace FactorClasses

variable {R : Type*} [CommRing R] [IsDomain R]

theorem of_dvd_of {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    of x hx ∣ of y hy ↔ x ∣ y := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨r, hr, rfl⟩ := a.exists_rep
    exact Associates.mk_dvd_mk.mp ⟨Associates.mk r, congrArg Subtype.val h⟩
  · rintro ⟨r, h⟩
    have hr : r ≠ 0 := fun hz => hy (by rw [h, hz, mul_zero])
    exact ⟨of r hr, Subtype.ext (show Associates.mk y = Associates.mk (x * r) by rw [h])⟩

theorem isUnit_iff_val_eq_one (a : FactorClasses R) : IsUnit a ↔ a.val = 1 := by
  constructor
  · intro ha
    exact (Associates.isUnit_iff_eq_one a.val).mp
      (ha.map (nonZeroDivisors (Associates R)).subtype)
  · intro ha
    have : a = 1 := Subtype.ext ha
    rw [this]
    exact isUnit_one

@[simp] theorem isUnit_of_iff {x : R} (hx : x ≠ 0) :
    IsUnit (of x hx) ↔ IsUnit x :=
  (isUnit_iff_val_eq_one _).trans Associates.mk_eq_one

theorem irreducible_of_iff {x : R} (hx : x ≠ 0) :
    Irreducible (of x hx) ↔ Irreducible x := by
  constructor
  · intro hi
    refine ⟨fun hu => hi.not_isUnit ((isUnit_of_iff hx).mpr hu), ?_⟩
    intro a b h
    have ha : a ≠ 0 := by intro hz; exact hx (by rw [h, hz, zero_mul])
    have hb : b ≠ 0 := by intro hz; exact hx (by rw [h, hz, mul_zero])
    have heq : of x hx = of a ha * of b hb := Subtype.ext (congrArg Associates.mk h)
    exact (hi.isUnit_or_isUnit heq).imp (isUnit_of_iff ha).mp (isUnit_of_iff hb).mp
  · intro hi
    refine ⟨fun hu => hi.not_isUnit ((isUnit_of_iff hx).mp hu), ?_⟩
    intro a b h
    obtain ⟨r, hr, rfl⟩ := a.exists_rep
    obtain ⟨s, hs, rfl⟩ := b.exists_rep
    have hm : Associates.mk x = Associates.mk r * Associates.mk s := congrArg Subtype.val h
    have hirr := (Associates.irreducible_mk.mpr hi).isUnit_or_isUnit hm
    exact hirr.imp
      (fun hu => (isUnit_of_iff hr).mpr (Associates.isUnit_mk.mp hu))
      (fun hu => (isUnit_of_iff hs).mpr (Associates.isUnit_mk.mp hu))

end FactorClasses

private theorem mulEquiv_dvd_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N)
    {a b : M} : e a ∣ e b ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨e.symm c, e.injective (by simpa only [map_mul, e.apply_symm_apply] using hc)⟩
  · rintro ⟨c, h⟩
    exact ⟨e c, by rw [h, map_mul]⟩

private def DvdMul {M : Type*} [CommMonoid M] (p : M) : Prop :=
  ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b

private theorem dvdMul_of_prime {R : Type*} [CommRing R] [IsDomain R]
    {x : R} (hp : Prime x) : DvdMul (FactorClasses.of x hp.ne_zero) := by
  intro a b hd
  obtain ⟨a, ha, rfl⟩ := a.exists_rep
  obtain ⟨b, hb, rfl⟩ := b.exists_rep
  exact (hp.dvd_mul.mp ((FactorClasses.of_dvd_of hp.ne_zero (mul_ne_zero ha hb)).mp hd)).imp
    (FactorClasses.of_dvd_of hp.ne_zero ha).mpr (FactorClasses.of_dvd_of hp.ne_zero hb).mpr

private theorem irreducible_inl_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (a : M) :
    Irreducible (a, (1 : N)) ↔ Irreducible a := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit (Prod.isUnit_iff.mpr ⟨hu, isUnit_one⟩), ?_⟩
    intro x y hxy
    have heq : (a, (1 : N)) = (x, 1) * (y, 1) := Prod.ext hxy (by simp)
    exact (h.isUnit_or_isUnit heq).imp
      (fun hu => (Prod.isUnit_iff.mp hu).1) (fun hu => (Prod.isUnit_iff.mp hu).1)
  · intro h
    refine ⟨fun hu => h.not_isUnit (Prod.isUnit_iff.mp hu).1, ?_⟩
    intro x y hxy
    have hy : x.2 * y.2 = 1 := (congrArg Prod.snd hxy).symm
    exact (h.isUnit_or_isUnit (congrArg Prod.fst hxy)).imp
      (fun hu => Prod.isUnit_iff.mpr ⟨hu, isUnit_of_mul_eq_one _ _ hy⟩)
      (fun hu => Prod.isUnit_iff.mpr ⟨hu, isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans hy)⟩)

private theorem irreducible_inr_iff {M N : Type*} [CommMonoid M] [CommMonoid N] (a : N) :
    Irreducible ((1 : M), a) ↔ Irreducible a :=
  (MulEquiv.irreducible_iff (x := (1, a)) (MulEquiv.prodComm : M × N ≃* N × M)).symm.trans
    (irreducible_inl_iff a)

/-- In a product of monoids with trivial units, irreducibles lie on the two coordinate axes. -/
theorem irreducible_prod_iff {M N : Type*} [CommMonoid M] [CommMonoid N]
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1) (p : M × N) :
    Irreducible p ↔ (Irreducible p.1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ Irreducible p.2) := by
  obtain ⟨m, n⟩ := p
  constructor
  · intro hp
    have heq := (Prod.fst_mul_snd (m, n)).symm
    rcases hp.isUnit_or_isUnit heq with h | h
    · have hm' : m = 1 := hm m (Prod.isUnit_iff.mp h).1
      subst m
      exact Or.inr ⟨rfl, (irreducible_inr_iff n).mp hp⟩
    · have hn' : n = 1 := hn n (Prod.isUnit_iff.mp h).2
      subst n
      exact Or.inl ⟨(irreducible_inl_iff m).mp hp, rfl⟩
  · rintro (⟨hp, rfl⟩ | ⟨rfl, hp⟩)
    · exact (irreducible_inl_iff m).mpr hp
    · exact (irreducible_inr_iff n).mpr hp

private theorem dvdMul_of_irreducible_prod {M N : Type*} [CommMonoid M] [CommMonoid N]
    (hm : ∀ m : M, IsUnit m → m = 1) (hn : ∀ n : N, IsUnit n → n = 1)
    (pm : ∀ m : M, Irreducible m → DvdMul m) (pn : ∀ n : N, Irreducible n → DvdMul n)
    {p : M × N} (hp : Irreducible p) : DvdMul p := by
  obtain ⟨m, n⟩ := p
  rcases (irreducible_prod_iff hm hn (m, n)).mp hp with ⟨hi, rfl⟩ | ⟨rfl, hi⟩
  · intro a b hd
    have hd' : m ∣ a.1 * b.1 := by
      obtain ⟨c, hc⟩ := hd
      exact ⟨c.1, congrArg Prod.fst hc⟩
    rcases pm m hi a.1 b.1 hd' with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨(c, a.2), Prod.ext hc (by simp)⟩
    · exact Or.inr ⟨(c, b.2), Prod.ext hc (by simp)⟩
  · intro a b hd
    have hd' : n ∣ a.2 * b.2 := by
      obtain ⟨c, hc⟩ := hd
      exact ⟨c.2, congrArg Prod.snd hc⟩
    rcases pn n hi a.2 b.2 hd' with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨(a.1, c), Prod.ext (by simp) hc⟩
    · exact Or.inr ⟨(b.1, c), Prod.ext (by simp) hc⟩

/-- The primality assertion of Theorem 2 follows from (5), primality in the
coefficient ring, and unique factorization in the localization. -/
theorem prime_of_irreducible_of_factorEquiv {B E L : Type*}
    [CommRing B] [IsDomain B] [CommRing E] [IsDomain E] [CommRing L] [IsDomain L]
    [UniqueFactorizationMonoid L] (e : FactorClasses E ≃* FactorClasses B × FactorClasses L)
    (hb : ∀ x : B, Irreducible x → Prime x) {p : E} (hp : Irreducible p) : Prime p := by
  have hi := (FactorClasses.irreducible_of_iff hp.ne_zero).mpr hp
  have he : Irreducible (e (FactorClasses.of p hp.ne_zero)) := hi.map e
  have hd := dvdMul_of_irreducible_prod
    (fun a ha => Subtype.ext ((FactorClasses.isUnit_iff_val_eq_one a).mp ha))
    (fun a ha => Subtype.ext ((FactorClasses.isUnit_iff_val_eq_one a).mp ha))
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := FactorClasses.exists_rep a
      exact dvdMul_of_prime (hb x ((FactorClasses.irreducible_of_iff hx).mp ha)))
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := FactorClasses.exists_rep a
      exact dvdMul_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
        ((FactorClasses.irreducible_of_iff hx).mp ha))) he
  refine ⟨hp.ne_zero, hp.not_isUnit, ?_⟩
  intro a b hab
  by_cases ha : a = 0
  · exact Or.inl (ha ▸ dvd_zero _)
  by_cases hb : b = 0
  · exact Or.inr (hb ▸ dvd_zero _)
  have h₁ := (mulEquiv_dvd_iff e).mpr
    ((FactorClasses.of_dvd_of hp.ne_zero (mul_ne_zero ha hb)).mpr hab)
  rw [show FactorClasses.of (a * b) (mul_ne_zero ha hb) =
      FactorClasses.of a ha * FactorClasses.of b hb from rfl, map_mul] at h₁
  exact (hd _ _ h₁).imp
    (fun h => (FactorClasses.of_dvd_of hp.ne_zero ha).mp ((mulEquiv_dvd_iff e).mp h))
    (fun h => (FactorClasses.of_dvd_of hp.ne_zero hb).mp ((mulEquiv_dvd_iff e).mp h))

end EValuesFactorization
