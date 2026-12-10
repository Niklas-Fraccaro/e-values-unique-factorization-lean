import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! The algebraic descent of §8, with the content and localization hypotheses explicit. -/

namespace EValuesFactorization

section Content

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]

/-- A multiplicative greatest divisor from the coefficient ring. -/
structure Content (f : B →+* E) where
  value : E → B
  dvd_iff (x : E) (b : B) : f b ∣ x ↔ b ∣ value x
  mul_associated (x y : E) : Associated (value (x * y)) (value x * value y)

namespace Content

variable {f : B →+* E} (c : Content f)

omit [IsDomain B] [IsDomain E] in
theorem dvd (x : E) : f (c.value x) ∣ x :=
  (c.dvd_iff x (c.value x)).mpr (dvd_refl _)

omit [IsDomain E] in
/-- The divisibility characterization determines scalar content up to a unit. -/
theorem associated_of_dvd_iff (x : E) (d : B) (hd : ∀ b : B, f b ∣ x ↔ b ∣ d) :
    Associated (c.value x) d :=
  associated_of_dvd_dvd ((hd _).mp (c.dvd x)) ((c.dvd_iff x d).mp ((hd d).mpr (dvd_refl d)))

omit [IsDomain B] [IsDomain E] in
theorem value_ne_zero {x : E} (hx : x ≠ 0) : c.value x ≠ 0 := by
  intro h
  have hd := c.dvd x
  rw [h, map_zero, zero_dvd_iff] at hd
  exact hx hd

omit [IsDomain E] in
theorem associated_of_associated {x y : E} (h : Associated x y) :
    Associated (c.value x) (c.value y) :=
  associated_of_dvd_dvd
    ((c.dvd_iff y _).mp ((c.dvd x).trans h.dvd))
    ((c.dvd_iff x _).mp ((c.dvd y).trans h.dvd'))

omit [IsDomain E] in
theorem scalar (hr : ∀ a b : B, f a ∣ f b → a ∣ b) (b : B) :
    Associated (c.value (f b)) b :=
  associated_of_dvd_dvd (hr _ _ (c.dvd (f b))) ((c.dvd_iff (f b) b).mp (dvd_refl _))

omit [IsDomain B] [IsDomain E] in
theorem mk_mul (x y : E) :
    Associates.mk (c.value (x * y)) = Associates.mk (c.value x) * Associates.mk (c.value y) :=
  Associates.mk_eq_mk_iff_associated.mpr (c.mul_associated x y)

omit [IsDomain E] in
theorem scalar_mul (hr : ∀ a b : B, f a ∣ f b → a ∣ b) (b : B) (x : E) :
    Associates.mk (c.value (f b * x)) = Associates.mk b * Associates.mk (c.value x) := by
  rw [c.mk_mul, Associates.mk_eq_mk_iff_associated.mpr (c.scalar hr b)]

omit [IsDomain E] in
/-- Remove the entire content. The remaining factor has unit content. -/
theorem exists_primitive {x : E} (hx : x ≠ 0)
    (hr : ∀ a b : B, f a ∣ f b → a ∣ b) :
    ∃ p : E, p ≠ 0 ∧ x = f (c.value x) * p ∧ IsUnit (c.value p) := by
  obtain ⟨p, hp⟩ := c.dvd x
  have hp0 : p ≠ 0 := by
    intro h
    exact hx (by rw [hp, h, mul_zero])
  refine ⟨p, hp0, hp, Associates.mk_eq_one.mp ?_⟩
  have h : Associates.mk (c.value x) * Associates.mk (c.value p) =
      Associates.mk (c.value x) * 1 := by
    rw [mul_one, ← c.scalar_mul hr, ← hp]
  exact mul_left_cancel₀ (Associates.mk_ne_zero.mpr (c.value_ne_zero hx)) h

end Content
end Content

section Localization

variable {B E L : Type*}
  [CommRing B] [IsDomain B] [CommRing E] [IsDomain E] [CommRing L] [IsDomain L]

/-- The fraction identities used in the descent. The last condition says that every
localized unit is a fraction of scalars. -/
structure ScalarLocalization (f : B →+* E) (j : E →+* L) : Prop where
  injective : Function.Injective j
  denominator_isUnit (b : B) (hb : b ≠ 0) : IsUnit (j (f b))
  clear (z : L) : ∃ (b : B) (x : E), b ≠ 0 ∧ z * j (f b) = j x
  clear_unit (z : L) (hz : IsUnit z) : ∃ a b : B, b ≠ 0 ∧ z * j (f b) = j (f a)

open scoped nonZeroDivisors

/-- The nonzero associate classes of a domain under multiplication. -/
abbrev FactorClasses (R : Type*) [CommRing R] [IsDomain R] :=
  ↥(nonZeroDivisors (Associates R))

namespace FactorClasses

variable {R : Type*} [CommRing R] [IsDomain R]

def of (x : R) (hx : x ≠ 0) : FactorClasses R :=
  ⟨Associates.mk x, mem_nonZeroDivisors_iff_ne_zero.mpr (Associates.mk_ne_zero.mpr hx)⟩

@[simp] theorem val_of (x : R) (hx : x ≠ 0) :
    (of x hx : Associates R) = Associates.mk x := rfl

theorem exists_rep (a : FactorClasses R) : ∃ (x : R) (hx : x ≠ 0), of x hx = a := by
  obtain ⟨x, h⟩ := Associates.exists_rep (a : Associates R)
  have hx := Associates.mk_ne_zero.mp (h ▸ mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  exact ⟨x, hx, Subtype.ext h⟩

end FactorClasses

variable {f : B →+* E} {j : E →+* L}
  (c : Content f) (loc : ScalarLocalization f j)
  (hr : ∀ a b : B, f a ∣ f b → a ∣ b)

omit [IsDomain B] [IsDomain E] [IsDomain L] in
include loc in
private theorem nonzero_image {x : E} (hx : x ≠ 0) : j x ≠ 0 :=
  fun h => hx (loc.injective (h.trans (map_zero j).symm))

private def factorMap (a : Associates E) : Associates B × Associates L :=
  Quotient.liftOn a
    (fun x => (Associates.mk (c.value x), Associates.mk (j x)))
    (fun _ _ h => Prod.ext
      (Associates.mk_eq_mk_iff_associated.mpr (c.associated_of_associated h))
      (Associates.mk_eq_mk_iff_associated.mpr (h.map j)))

private def factorHom : FactorClasses E →* FactorClasses B × FactorClasses L where
  toFun a :=
    ⟨⟨(factorMap (j := j) c a.1).1, by
        obtain ⟨x, hx, rfl⟩ := a.exists_rep
        exact mem_nonZeroDivisors_iff_ne_zero.mpr
          (Associates.mk_ne_zero.mpr (c.value_ne_zero hx))⟩,
      ⟨(factorMap (j := j) c a.1).2, by
        obtain ⟨x, hx, rfl⟩ := a.exists_rep
        exact mem_nonZeroDivisors_iff_ne_zero.mpr
          (Associates.mk_ne_zero.mpr (nonzero_image loc hx))⟩⟩
  map_one' := by
    apply Prod.ext <;> apply Subtype.ext
    · change Associates.mk (c.value 1) = 1
      exact (Associates.mk_eq_mk_iff_associated.mpr
        (show Associated (c.value 1) 1 from by simpa using c.scalar hr 1))
    · change Associates.mk (j 1) = 1
      rw [map_one, Associates.mk_one]
  map_mul' a b := by
    obtain ⟨x, hx, rfl⟩ := a.exists_rep
    obtain ⟨y, hy, rfl⟩ := b.exists_rep
    exact Prod.ext (Subtype.ext (c.mk_mul x y)) (Subtype.ext (by
      change Associates.mk (j (x * y)) = Associates.mk (j x) * Associates.mk (j y)
      rw [map_mul, Associates.mk_mul_mk]))

include loc hr in
private theorem factorHom_injective : Function.Injective (factorHom c loc hr) := by
  intro x y h
  obtain ⟨x, hx, rfl⟩ := x.exists_rep
  obtain ⟨y, hy, rfl⟩ := y.exists_rep
  have hc : Associates.mk (c.value x) = Associates.mk (c.value y) :=
    congrArg (fun p : FactorClasses B × FactorClasses L => p.1.val) h
  have hj : Associated (j x) (j y) := Associates.mk_eq_mk_iff_associated.mp
    (congrArg (fun p : FactorClasses B × FactorClasses L => p.2.val) h)
  obtain ⟨u, hu⟩ := hj
  obtain ⟨a, b, hb, hab⟩ := loc.clear_unit u u.isUnit
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hab
    exact (mul_ne_zero u.ne_zero (loc.denominator_isUnit b hb).ne_zero) hab
  have hf : f a ≠ 0 := by
    intro h
    exact (loc.denominator_isUnit a ha).ne_zero (by rw [h, map_zero])
  have heq : f a * x = f b * y := by
    apply loc.injective
    rw [map_mul, map_mul, ← hab, ← hu]
    rw [mul_comm (↑u : L) (j (f b)), mul_assoc, mul_comm (↑u : L) (j x)]
  have hab' : Associated a b := by
    have h' := congrArg (fun t => Associates.mk (c.value t)) heq
    change Associates.mk (c.value (f a * x)) = Associates.mk (c.value (f b * y)) at h'
    rw [c.scalar_mul hr, c.scalar_mul hr, ← hc] at h'
    exact Associates.mk_eq_mk_iff_associated.mp
      (mul_right_cancel₀ (Associates.mk_ne_zero.mpr (c.value_ne_zero hx)) h')
  obtain ⟨v, hv⟩ := hab'
  have hm := congrArg f hv
  rw [map_mul] at hm
  rw [← hm, mul_assoc] at heq
  have hxy : x = f (v : B) * y := mul_left_cancel₀ hf heq
  apply Subtype.ext
  apply Associates.mk_eq_mk_iff_associated.mpr
  rw [hxy]
  exact associated_unit_mul_left y _ (v.isUnit.map f)

include loc hr in
private theorem factorHom_surjective : Function.Surjective (factorHom c loc hr) := by
  intro pair
  obtain ⟨a, z⟩ := pair
  obtain ⟨a, ha, rfl⟩ := a.exists_rep
  obtain ⟨z, hz, rfl⟩ := z.exists_rep
  obtain ⟨b, x, hb, hclear⟩ := loc.clear z
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hclear
    exact (mul_ne_zero hz (loc.denominator_isUnit b hb).ne_zero) hclear
  obtain ⟨p, hp, hxp, hprim⟩ := c.exists_primitive hx hr
  have hfa : f a ≠ 0 := by
    intro h
    exact (loc.denominator_isUnit a ha).ne_zero (by rw [h, map_zero])
  refine ⟨FactorClasses.of (f a * p) (mul_ne_zero hfa hp), Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    change Associates.mk (c.value (f a * p)) = Associates.mk a
    rw [c.scalar_mul hr, Associates.mk_eq_one.mpr hprim, mul_one]
  · apply Subtype.ext
    apply Associates.mk_eq_mk_iff_associated.mpr
    change Associated (j (f a * p)) z
    rw [map_mul]
    have h₁ : Associated (j (f a) * j p) (j p) :=
      associated_unit_mul_left _ _ (loc.denominator_isUnit a ha)
    have h₂ : Associated (j x) (j p) := by
      rw [hxp, map_mul]
      exact associated_unit_mul_left _ _ (loc.denominator_isUnit _ (c.value_ne_zero hx))
    have h₃ : Associated z (j x) := by
      rw [← hclear]
      exact (associated_mul_unit_left _ _ (loc.denominator_isUnit b hb)).symm
    exact h₁.trans (h₂.symm.trans h₃.symm)

/-- Equation (5), as a multiplicative equivalence on nonzero associate classes. -/
noncomputable def factorEquiv : FactorClasses E ≃* (FactorClasses B × FactorClasses L) :=
  MulEquiv.ofBijective (factorHom c loc hr)
    ⟨factorHom_injective c loc hr, factorHom_surjective c loc hr⟩

@[simp] theorem factorEquiv_of (x : E) (hx : x ≠ 0) :
    factorEquiv c loc hr (FactorClasses.of x hx) =
      (FactorClasses.of (c.value x) (c.value_ne_zero hx),
        FactorClasses.of (j x) (nonzero_image loc hx)) := rfl

end Localization
end EValuesFactorization
