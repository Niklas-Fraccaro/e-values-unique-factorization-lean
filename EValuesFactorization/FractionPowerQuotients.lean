import EValuesFactorization.FractionDivisorGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Power quotients of fraction-field units, computed by reducing prime multiplicities. -/

noncomputable section

namespace EValuesFactorization

section DivisorsMod

variable (ι : Type*) (n : ℕ)

/-- Reduction modulo `n` of a finitely supported integer divisor. -/
def finsuppReduceMod : (ι →₀ ℤ) →+ (ι →₀ ZMod n) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod n))

@[simp] theorem finsuppReduceMod_apply (d : ι →₀ ℤ) (i : ι) :
    finsuppReduceMod ι n d i = (d i : ZMod n) := rfl

theorem finsuppReduceMod_surjective : Function.Surjective (finsuppReduceMod ι n) :=
  Finsupp.mapRange_surjective (fun z : ℤ => (z : ZMod n)) Int.cast_zero ZMod.intCast_surjective

theorem finsuppReduceMod_eq_zero_iff_multiple (d : ι →₀ ℤ) :
    finsuppReduceMod ι n d = 0 ↔ ∃ e : ι →₀ ℤ, n • e = d := by
  constructor
  · intro h
    refine ⟨d.mapRange (fun t => t / (n : ℤ)) (Int.zero_ediv _), ?_⟩
    ext i
    have hi := congrArg (fun f : ι →₀ ZMod n => f i) h
    change (d i : ZMod n) = 0 at hi
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (d i) n).mp hi
    change (n • d.mapRange (fun t => t / (n : ℤ)) (Int.zero_ediv _)) i = d i
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply, mul_comm]
    exact Int.ediv_mul_cancel hd
  · rintro ⟨e, rfl⟩
    ext i
    rw [finsuppReduceMod_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end DivisorsMod

section FractionPower

variable (R F : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ)

/-- The prime exponents of a nonzero fraction, reduced modulo `n`. -/
def fractionDivisorMod : Additive Fˣ →+ (PrimeAssociates R →₀ ZMod n) :=
  (finsuppReduceMod (PrimeAssociates R) n).comp (fractionDivisor R F)

@[simp] theorem fractionDivisorMod_apply (x : Additive Fˣ) (p : PrimeAssociates R) :
    fractionDivisorMod R F n x p = (fractionDivisor R F x p : ZMod n) := rfl

theorem fractionDivisorMod_surjective : Function.Surjective (fractionDivisorMod R F n) :=
  (finsuppReduceMod_surjective (PrimeAssociates R) n).comp (fractionDivisor_surjective R F)

/-- If every domain unit has an `n`th root that is a domain unit, the reduced divisor vanishes
exactly on the `n`th powers. -/
theorem fractionDivisorMod_eq_zero_iff
    (hunits : Function.Surjective (fun v : Rˣ => v ^ n)) (x : Additive Fˣ) :
    fractionDivisorMod R F n x = 0 ↔ ∃ y : Additive Fˣ, n • y = x := by
  change finsuppReduceMod (PrimeAssociates R) n (fractionDivisor R F x) = 0 ↔ _
  rw [finsuppReduceMod_eq_zero_iff_multiple, fractionDivisor_nsmul_iff]
  constructor
  · rintro ⟨v, y, hx⟩
    obtain ⟨w, hw⟩ := hunits v
    refine ⟨Additive.ofMul (Units.map (algebraMap R F).toMonoidHom w) + y, ?_⟩
    rw [nsmul_add, hx, ← hw, map_pow, ofMul_pow]
  · rintro ⟨y, rfl⟩
    refine ⟨1, y, ?_⟩
    rw [map_one]
    exact (zero_add _).symm

theorem fractionDivisorMod_ker (hunits : Function.Surjective (fun v : Rˣ => v ^ n)) :
    (fractionDivisorMod R F n).ker =
      (nsmulAddMonoidHom n : Additive Fˣ →+ Additive Fˣ).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  exact fractionDivisorMod_eq_zero_iff R F n hunits x

/-- The `n`th-power quotient of fraction-field units is the group of finite prime divisors
with coefficients in `ZMod n` when `n`th powers are surjective on the domain units. -/
def fractionPowerQuotientEquivDivisorsMod
    (hunits : Function.Surjective (fun v : Rˣ => v ^ n)) :
    (Additive Fˣ ⧸ (nsmulAddMonoidHom n : Additive Fˣ →+ Additive Fˣ).range) ≃+
      (PrimeAssociates R →₀ ZMod n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (fractionDivisorMod_ker R F n hunits).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (fractionDivisorMod R F n) (fractionDivisorMod_surjective R F n))

@[simp] theorem fractionPowerQuotientEquivDivisorsMod_mk
    (hunits : Function.Surjective (fun v : Rˣ => v ^ n)) (x : Additive Fˣ) :
    fractionPowerQuotientEquivDivisorsMod R F n hunits (QuotientAddGroup.mk x) =
      fractionDivisorMod R F n x := by
  rw [fractionPowerQuotientEquivDivisorsMod, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

end FractionPower


section Polynomial

variable {σ k : Type*} [Field k]

/-- A unit in a multivariate polynomial ring over a field is constant. -/
theorem mvPolynomial_eq_C_of_isUnit {p : MvPolynomial σ k} (hp : IsUnit p) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  classical
  have hdegrees (i : σ) : MvPolynomial.degreeOf i p = 0 := by
    let e := (Equiv.optionSubtypeNe i).symm
    have hi := Polynomial.natDegree_eq_zero_of_isUnit
      ((hp.map (MvPolynomial.rename e)).map (MvPolynomial.optionEquivLeft k _))
    rw [MvPolynomial.natDegree_optionEquivLeft] at hi
    have he : e i = none := Equiv.optionSubtypeNe_symm_self i
    rwa [← he, MvPolynomial.degreeOf_rename_of_injective e.injective] at hi
  apply MvPolynomial.ext
  intro d
  by_cases hd : d = 0
  · subst d
    rw [MvPolynomial.coeff_zero_C]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra h
    have hdmem := MvPolynomial.mem_support_iff.mpr h
    apply hd
    ext i
    have hi := MvPolynomial.monomial_le_degreeOf i hdmem
    rw [hdegrees i] at hi
    exact Nat.eq_zero_of_le_zero hi

variable [IsAlgClosed k]

/-- Over an algebraically closed field every multivariate polynomial unit has positive
integer roots among the units. -/
theorem mvPolynomialUnits_pow_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun u : (MvPolynomial σ k)ˣ => u ^ n) := by
  intro u
  let a := MvPolynomial.coeff 0 (u : MvPolynomial σ k)
  have hu : (u : MvPolynomial σ k) = MvPolynomial.C a :=
    mvPolynomial_eq_C_of_isUnit u.isUnit
  have ha : a ≠ 0 := fun h => u.ne_zero (by rw [hu, h, map_zero])
  obtain ⟨b, hba⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hba
    exact ha hba.symm
  refine ⟨Units.map (MvPolynomial.C : k →+* MvPolynomial σ k).toMonoidHom (Units.mk0 b hb),
    Units.ext ?_⟩
  change (MvPolynomial.C b : MvPolynomial σ k) ^ n = (u : MvPolynomial σ k)
  rw [← map_pow, hba, hu]

/-- The power quotient of the rational function field over an algebraically closed field. -/
def mvPolynomialFractionPowerQuotientEquivDivisorsMod {n : ℕ} (hn : 0 < n) :
    let F := FractionRing (MvPolynomial σ k)
    (Additive Fˣ ⧸ (nsmulAddMonoidHom n : Additive Fˣ →+ Additive Fˣ).range) ≃+
      (PrimeAssociates (MvPolynomial σ k) →₀ ZMod n) :=
  fractionPowerQuotientEquivDivisorsMod (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
    n (mvPolynomialUnits_pow_surjective hn)

end Polynomial
end EValuesFactorization
