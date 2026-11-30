import Mathlib.Algebra.Ring.Regular
import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The principal divisor map of the fraction field of a unique factorization domain. -/

noncomputable section

open scoped nonZeroDivisors

namespace EValuesFactorization

/-- The prime associate classes of a unique factorization domain, indexed by irreducibles. -/
abbrev PrimeAssociates (R : Type*) [CommRing R] :=
  {p : Associates R // Irreducible p}

section Integral

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private def multisetPrimeDivisor : Multiset (PrimeAssociates R) →+ (PrimeAssociates R →₀ ℤ) := by
  classical
  exact (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)).comp
    (Multiset.toFinsupp.toAddMonoidHom)

/-- The vector of prime multiplicities of an element, viewed as an integer divisor. -/
def integralPrincipalDivisor (a : R) : PrimeAssociates R →₀ ℤ :=
  multisetPrimeDivisor (Associates.factors' a)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
private theorem multisetPrimeDivisor_injective :
    Function.Injective (multisetPrimeDivisor (R := R)) := by
  classical
  intro s t h
  apply Multiset.toFinsupp.injective
  ext p
  exact Int.ofNat.inj (congrArg (fun f : PrimeAssociates R →₀ ℤ => f p) h)

theorem integralPrincipalDivisor_of_isUnit {a : R} (ha : IsUnit a) :
    integralPrincipalDivisor a = 0 := by
  have hf : (↑(Associates.factors' a) : Associates.FactorSet R) =
      (↑(0 : Multiset (PrimeAssociates R)) : Associates.FactorSet R) := by
    rw [← Associates.factors_mk a ha.ne_zero, Associates.mk_eq_one.mpr ha, Associates.factors_one]
    rfl
  rw [integralPrincipalDivisor, WithTop.coe_eq_coe.mp hf, map_zero]

theorem integralPrincipalDivisor_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    integralPrincipalDivisor (a * b) = integralPrincipalDivisor a + integralPrincipalDivisor b := by
  have hf : (↑(Associates.factors' (a * b)) : Associates.FactorSet R) =
      (↑(Associates.factors' a + Associates.factors' b) : Associates.FactorSet R) := by
    rw [← Associates.factors_mk (a * b) (mul_ne_zero ha hb), ← Associates.mk_mul_mk,
      Associates.factors_mul, Associates.factors_mk a ha, Associates.factors_mk b hb,
      Associates.FactorSet.coe_add]
  rw [integralPrincipalDivisor, WithTop.coe_eq_coe.mp hf, map_add]
  rfl

theorem associated_of_integralPrincipalDivisor_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : integralPrincipalDivisor a = integralPrincipalDivisor b) : Associated a b := by
  apply Associates.mk_eq_mk_iff_associated.mp
  apply Associates.eq_of_factors_eq_factors
  rw [Associates.factors_mk a ha, Associates.factors_mk b hb, multisetPrimeDivisor_injective h]

theorem integralPrincipalDivisor_of_irreducible {a : R} (ha : Irreducible a) :
    integralPrincipalDivisor a = Finsupp.single ⟨Associates.mk a, Associates.irreducible_mk.mpr ha⟩ 1 := by
  classical
  let p : PrimeAssociates R := ⟨Associates.mk a, Associates.irreducible_mk.mpr ha⟩
  have hf : (↑(Associates.factors' a) : Associates.FactorSet R) =
      (↑({p} : Multiset (PrimeAssociates R)) : Associates.FactorSet R) := by
    rw [← Associates.factors_mk a ha.ne_zero]
    exact Associates.factors_self p.property
  rw [integralPrincipalDivisor, WithTop.coe_eq_coe.mp hf]
  change Finsupp.mapRange (fun n : ℕ => (n : ℤ)) rfl (Multiset.toFinsupp {p}) = _
  rw [Multiset.toFinsupp_singleton, Finsupp.mapRange_single]
  rfl

variable (R)

private def integralPrincipalDivisorHom :
    (nonZeroDivisors R) →* Multiplicative (PrimeAssociates R →₀ ℤ) where
  toFun a := Multiplicative.ofAdd (integralPrincipalDivisor (a : R))
  map_one' := integralPrincipalDivisor_of_isUnit isUnit_one
  map_mul' a b := integralPrincipalDivisor_mul
    (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (mem_nonZeroDivisors_iff_ne_zero.mp b.property)

end Integral

section Fractions

variable (R F : Type*) [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- The image of a nonzero element of the domain as a fraction-field unit. -/
def fractionUnitOfNonzero : (nonZeroDivisors R) →* Fˣ where
  toFun a := Units.mk0 (algebraMap R F a) (by
    simpa only [map_zero] using (IsFractionRing.injective R F).ne
      (mem_nonZeroDivisors_iff_ne_zero.mp a.property))
  map_one' := Units.ext (map_one _)
  map_mul' a b := Units.ext (map_mul _ (a : R) (b : R))

@[simp] theorem fractionUnitOfNonzero_coe (a : nonZeroDivisors R) :
    (fractionUnitOfNonzero R F a : F) = algebraMap R F (a : R) := rfl

private def fractionUnitLocalizationMap :
    Submonoid.LocalizationMap (⊤ : Submonoid (nonZeroDivisors R)) Fˣ :=
  (fractionUnitOfNonzero R F).toLocalizationMap (fun _ => Group.isUnit _)
    (fun u => by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) (u : F)
      have hb : algebraMap R F (b : R) ≠ 0 := by
        simpa only [map_zero] using (IsFractionRing.injective R F).ne
          (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
      have ha : a ≠ 0 := by
        intro h
        rw [h, map_zero] at hab
        exact mul_ne_zero u.ne_zero hb hab
      exact ⟨(⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, ⟨b, Submonoid.mem_top b⟩),
        Units.ext hab⟩)
    (fun a b h => by
      have heq : a = b := Subtype.ext ((IsFractionRing.injective R F)
        (congrArg (fun u : Fˣ => (u : F)) h))
      exact ⟨1, by rw [heq]⟩)

variable [UniqueFactorizationMonoid R]

/-- The divisor of a nonzero fraction is the prime multiplicity vector of its numerator
minus that of its denominator. -/
def fractionDivisor : Additive Fˣ →+ (PrimeAssociates R →₀ ℤ) :=
  MonoidHom.toAdditive' ((fractionUnitLocalizationMap R F).lift
    (g := integralPrincipalDivisorHom R) (fun _ => Group.isUnit _))

@[simp] theorem fractionDivisor_ofNonzero (a : nonZeroDivisors R) :
    fractionDivisor R F (Additive.ofMul (fractionUnitOfNonzero R F a)) =
      integralPrincipalDivisor (a : R) :=
  (fractionUnitLocalizationMap R F).lift_eq
    (g := integralPrincipalDivisorHom R) (fun _ => Group.isUnit _) a

theorem fractionDivisor_eq_sub_of_mul_eq (u : Fˣ) (a b : nonZeroDivisors R)
    (h : u * fractionUnitOfNonzero R F b = fractionUnitOfNonzero R F a) :
    fractionDivisor R F (Additive.ofMul u) =
      integralPrincipalDivisor (a : R) - integralPrincipalDivisor (b : R) := by
  apply eq_sub_of_add_eq
  have heq := congrArg (fun x : Fˣ => fractionDivisor R F (Additive.ofMul x)) h
  change fractionDivisor R F (Additive.ofMul u +
    Additive.ofMul (fractionUnitOfNonzero R F b)) =
      fractionDivisor R F (Additive.ofMul (fractionUnitOfNonzero R F a)) at heq
  simpa only [map_add, fractionDivisor_ofNonzero] using heq

@[simp] theorem fractionDivisor_div (a b : nonZeroDivisors R) :
    fractionDivisor R F (Additive.ofMul (fractionUnitOfNonzero R F a /
      fractionUnitOfNonzero R F b)) =
      integralPrincipalDivisor (a : R) - integralPrincipalDivisor (b : R) :=
  fractionDivisor_eq_sub_of_mul_eq R F _ a b (div_mul_cancel _ _)

/-- The divisor is zero exactly for fractions coming from a unit of the domain. -/
theorem fractionDivisor_eq_zero_iff (u : Fˣ) :
    fractionDivisor R F (Additive.ofMul u) = 0 ↔
      ∃ v : Rˣ, Units.map (algebraMap R F).toMonoidHom v = u := by
  constructor
  · intro hu
    obtain ⟨⟨a, b⟩, hab⟩ := (fractionUnitLocalizationMap R F).surj u
    change u * fractionUnitOfNonzero R F b.val = fractionUnitOfNonzero R F a at hab
    rw [fractionDivisor_eq_sub_of_mul_eq R F u a b.val hab, sub_eq_zero] at hu
    obtain ⟨v, hv⟩ := associated_of_integralPrincipalDivisor_eq
      (mem_nonZeroDivisors_iff_ne_zero.mp b.val.property)
      (mem_nonZeroDivisors_iff_ne_zero.mp a.property) hu.symm
    have hv' : Units.map (algebraMap R F).toMonoidHom v * fractionUnitOfNonzero R F b.val =
        fractionUnitOfNonzero R F a := by
      apply Units.ext
      change algebraMap R F (v : R) * algebraMap R F (b.val : R) = algebraMap R F (a : R)
      rw [mul_comm, ← map_mul, hv]
    exact ⟨v, mul_right_cancel (hv'.trans hab.symm)⟩
  · rintro ⟨v, rfl⟩
    let a : nonZeroDivisors R := ⟨v, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_zero⟩
    have ha : fractionUnitOfNonzero R F a = Units.map (algebraMap R F).toMonoidHom v :=
      Units.ext rfl
    rw [← ha, fractionDivisor_ofNonzero]
    exact integralPrincipalDivisor_of_isUnit v.isUnit

/-- Every finitely supported integer divisor is the divisor of a nonzero fraction. -/
theorem fractionDivisor_surjective : Function.Surjective (fractionDivisor R F) := by
  classical
  have hsingle (p : PrimeAssociates R) : ∃ u : Additive Fˣ,
      fractionDivisor R F u = Finsupp.single p 1 := by
    obtain ⟨a, ha⟩ := Associates.mk_surjective p.val
    have h : Irreducible a := Associates.irreducible_mk.mp (ha.symm ▸ p.property)
    let r : nonZeroDivisors R := ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h.ne_zero⟩
    refine ⟨Additive.ofMul (fractionUnitOfNonzero R F r), ?_⟩
    rw [fractionDivisor_ofNonzero]
    change integralPrincipalDivisor a = _
    rw [integralPrincipalDivisor_of_irreducible h]
    exact congrArg (fun q : PrimeAssociates R => Finsupp.single q (1 : ℤ)) (Subtype.ext ha)
  intro d
  induction d using Finsupp.induction with
  | zero => exact ⟨0, map_zero _⟩
  | single_add p n d _ _ ih =>
    obtain ⟨u, hu⟩ := hsingle p
    obtain ⟨v, hv⟩ := ih
    refine ⟨n • u + v, ?_⟩
    rw [map_add, map_zsmul, hu, hv, Finsupp.smul_single]
    simp


/-- The kernel is the image of the units of the domain. -/
theorem fractionDivisor_ker :
    (fractionDivisor R F).ker =
      (MonoidHom.toAdditive (Units.map (algebraMap R F).toMonoidHom)).range := by
  ext u
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  exact fractionDivisor_eq_zero_iff R F (Additive.toMul u)

/-- Fraction-field units modulo domain units form the free abelian group on the prime
associate classes. -/
def fractionUnitsQuotientEquivDivisors :
    (Additive Fˣ ⧸ (MonoidHom.toAdditive (Units.map (algebraMap R F).toMonoidHom)).range) ≃+
      (PrimeAssociates R →₀ ℤ) := by
  rw [← fractionDivisor_ker R F]
  exact QuotientAddGroup.quotientKerEquivOfSurjective
    (fractionDivisor R F) (fractionDivisor_surjective R F)

/-- A fraction whose divisor is a multiple of `n` is a domain unit times an `n`th power. -/
theorem fractionDivisor_nsmul_iff (n : ℕ) (x : Additive Fˣ) :
    (∃ d : PrimeAssociates R →₀ ℤ, n • d = fractionDivisor R F x) ↔
      ∃ (v : Rˣ) (y : Additive Fˣ),
        x = Additive.ofMul (Units.map (algebraMap R F).toMonoidHom v) + n • y := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, rfl⟩ := fractionDivisor_surjective R F d
    have hz : fractionDivisor R F (x - n • y) = 0 := by
      rw [map_sub, map_nsmul, hd, sub_self]
    obtain ⟨v, hv⟩ := (fractionDivisor_eq_zero_iff R F (Additive.toMul (x - n • y))).mp hz
    have h : Additive.ofMul (Units.map (algebraMap R F).toMonoidHom v) = x - n • y := hv
    exact ⟨v, y, by rw [h, sub_add_cancel]⟩
  · rintro ⟨v, y, rfl⟩
    have hv := (fractionDivisor_eq_zero_iff R F (Units.map (algebraMap R F).toMonoidHom v)).mpr
      ⟨v, rfl⟩
    exact ⟨fractionDivisor R F y, by rw [map_add, hv, zero_add, map_nsmul]⟩
end Fractions

end EValuesFactorization
