import EValuesFactorization.FractionDivisorLimit
import EValuesFactorization.FractionPowerQuotients
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Kummer power quotients from a free additive quotient and divisible units. -/

noncomputable section

namespace EValuesFactorization

/-- The quotient of an additive group by the image of multiplication by a natural number. -/
abbrev AdditivePowerQuotient (G : Type*) [AddCommGroup G] (n : ℕ) :=
  G ⧸ (nsmulAddMonoidHom n : G →+ G).range

section Reduction

variable (G : Type*) [AddCommGroup G] {m n : ℕ}

/-- If `m ∣ n`, every `n`th power is an `m`th power, giving the quotient reduction. -/
def additivePowerQuotientReduce (h : m ∣ n) :
    AdditivePowerQuotient G n →+ AdditivePowerQuotient G m :=
  QuotientAddGroup.map (nsmulAddMonoidHom n : G →+ G).range
    (nsmulAddMonoidHom m : G →+ G).range (AddMonoidHom.id G) (by
      obtain ⟨r, rfl⟩ := h
      intro x hx
      change x ∈ (nsmulAddMonoidHom m : G →+ G).range
      obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
      apply AddMonoidHom.mem_range.mpr
      refine ⟨r • y, ?_⟩
      change m • (r • y) = (m * r) • y
      rw [Nat.mul_comm m r, mul_nsmul])

@[simp] theorem additivePowerQuotientReduce_mk (h : m ∣ n) (x : G) :
    additivePowerQuotientReduce G h (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk x := rfl

variable (ι : Type*)

/-- Coordinatewise reduction on the finitely supported residue groups. -/
def finsuppZModReduce (h : m ∣ n) : (ι →₀ ZMod n) →+ (ι →₀ ZMod m) :=
  Finsupp.mapRange.addMonoidHom (ZMod.castHom h (ZMod m)).toAddMonoidHom

@[simp] theorem finsuppZModReduce_finsuppReduceMod (h : m ∣ n) (d : ι →₀ ℤ) :
    finsuppZModReduce ι h (finsuppReduceMod ι n d) = finsuppReduceMod ι m d := by
  ext i
  exact map_intCast (ZMod.castHom h (ZMod m)) (d i)

end Reduction

section FreeQuotient

variable {G ι : Type*} [AddCommGroup G] (q : G →+ (ι →₀ ℤ))
  (hq : Function.Surjective q) (n : ℕ)
  (hdiv : ∀ x : G, q x = 0 → ∃ y : G, n • y = x)

private def freeQuotientResidues : G →+ (ι →₀ ZMod n) :=
  (finsuppReduceMod ι n).comp q

include hq hdiv in
private theorem freeQuotientResidues_ker :
    (freeQuotientResidues q n).ker = (nsmulAddMonoidHom n : G →+ G).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  change finsuppReduceMod ι n (q x) = 0 ↔ ∃ y : G, n • y = x
  rw [finsuppReduceMod_eq_zero_iff_multiple]
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨y, hy⟩ := hq d
    have hz : q (x - n • y) = 0 := by
      rw [map_sub, map_nsmul, hy, hd, sub_self]
    obtain ⟨z, hzne⟩ := hdiv (x - n • y) hz
    exact ⟨z + y, by rw [nsmul_add, hzne, sub_add_cancel]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨q y, (map_nsmul q n y).symm⟩

/-- A free-abelian quotient of a group identifies its power quotient with the residue
vectors when every kernel element has an `n`th root. -/
def freeQuotientPowerEquiv : AdditivePowerQuotient G n ≃+ (ι →₀ ZMod n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (freeQuotientResidues_ker q hq n hdiv).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (freeQuotientResidues q n)
      ((finsuppReduceMod_surjective ι n).comp hq))

@[simp] theorem freeQuotientPowerEquiv_mk (x : G) :
    freeQuotientPowerEquiv q hq n hdiv (QuotientAddGroup.mk x) =
      finsuppReduceMod ι n (q x) := rfl

/-- The equivalences use the same integer coordinates for every exponent, and commute
with reduction when one exponent divides another. -/
theorem freeQuotientPowerEquiv_reduce {m n' : ℕ} (hmn : m ∣ n')
    (hm : ∀ x : G, q x = 0 → ∃ y : G, m • y = x)
    (hn' : ∀ x : G, q x = 0 → ∃ y : G, n' • y = x)
    (x : AdditivePowerQuotient G n') :
    freeQuotientPowerEquiv q hq m hm (additivePowerQuotientReduce G hmn x) =
      finsuppZModReduce ι hmn (freeQuotientPowerEquiv q hq n' hn' x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (nsmulAddMonoidHom n' : G →+ G).range x
  change freeQuotientPowerEquiv q hq m hm
      (additivePowerQuotientReduce G hmn (QuotientAddGroup.mk y)) =
    finsuppZModReduce ι hmn (freeQuotientPowerEquiv q hq n' hn' (QuotientAddGroup.mk y))
  rw [additivePowerQuotientReduce_mk, freeQuotientPowerEquiv_mk,
    freeQuotientPowerEquiv_mk, finsuppZModReduce_finsuppReduceMod]

end FreeQuotient

section Fractions

variable {E F ι : Type*} [CommRing E] [Field F] [Algebra E F]
  (e : FractionUnitQuotient E F ≃+ (ι →₀ ℤ))

private def fractionFreeCoordinates : Additive Fˣ →+ (ι →₀ ℤ) :=
  e.toAddMonoidHom.comp (QuotientAddGroup.mk' (integralUnitSubgroup E F))

private theorem fractionFreeCoordinates_surjective :
    Function.Surjective (fractionFreeCoordinates e) :=
  e.surjective.comp (QuotientAddGroup.mk'_surjective (integralUnitSubgroup E F))

private theorem fractionFreeCoordinates_ker_divisible (n : ℕ)
    (hn : Function.Surjective (fun v : Eˣ => v ^ n)) (x : Additive Fˣ)
    (hx : fractionFreeCoordinates e x = 0) : ∃ y : Additive Fˣ, n • y = x := by
  have hz : QuotientAddGroup.mk' (integralUnitSubgroup E F) x = 0 :=
    e.injective (hx.trans (map_zero e).symm)
  obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq_zero_iff x).mp hz)
  obtain ⟨v, hv⟩ := hn (Additive.toMul u)
  refine ⟨ringAdditiveUnitsMap (algebraMap E F) (Additive.ofMul v), ?_⟩
  have h : n • Additive.ofMul v = u := hv
  rw [← map_nsmul, h, hu]

/-- A free basis of the fraction-unit quotient and roots in the domain's unit group give
the Kummer power quotient, with no factoriality required for the ambient ring. -/
def ambientFractionPowerQuotientEquiv (n : ℕ)
    (hn : Function.Surjective (fun v : Eˣ => v ^ n)) :
    AdditivePowerQuotient (Additive Fˣ) n ≃+ (ι →₀ ZMod n) :=
  freeQuotientPowerEquiv (fractionFreeCoordinates e)
    (fractionFreeCoordinates_surjective e) n (fractionFreeCoordinates_ker_divisible e n hn)

@[simp] theorem ambientFractionPowerQuotientEquiv_mk (n : ℕ)
    (hn : Function.Surjective (fun v : Eˣ => v ^ n)) (x : Additive Fˣ) :
    ambientFractionPowerQuotientEquiv e n hn (QuotientAddGroup.mk x) =
      finsuppReduceMod ι n (e (QuotientAddGroup.mk x)) := rfl

theorem ambientFractionPowerQuotientEquiv_reduce {m n : ℕ} (hmn : m ∣ n)
    (hm : Function.Surjective (fun v : Eˣ => v ^ m))
    (hn : Function.Surjective (fun v : Eˣ => v ^ n))
    (x : AdditivePowerQuotient (Additive Fˣ) n) :
    ambientFractionPowerQuotientEquiv e m hm (additivePowerQuotientReduce (Additive Fˣ) hmn x) =
      finsuppZModReduce ι hmn (ambientFractionPowerQuotientEquiv e n hn x) :=
  freeQuotientPowerEquiv_reduce (fractionFreeCoordinates e)
    (fractionFreeCoordinates_surjective e) hmn
    (fractionFreeCoordinates_ker_divisible e m hm)
    (fractionFreeCoordinates_ker_divisible e n hn) x

end Fractions


section Characters

variable {A : Type*} [AddCommGroup A]

private def zmodCharacter (n : ℕ) (a : A) (ha : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨
    { toFun := fun z => z • a
      map_zero' := zero_zsmul a
      map_add' := fun x y => add_zsmul a x y },
    by
      change (n : ℤ) • a = 0
      simpa only [natCast_zsmul] using ha⟩

private theorem zmodCharacter_intCast (n : ℕ) (a : A) (ha : n • a = 0) (z : ℤ) :
    zmodCharacter n a ha (z : ZMod n) = z • a :=
  ZMod.lift_coe n _ z

private theorem single_intCast_eq_zsmul {ι : Type*} {n : ℕ} (i : ι) (z : ℤ) :
    Finsupp.single i (z : ZMod n) = z • Finsupp.single i (1 : ZMod n) := by
  simp [Finsupp.smul_single, zsmul_eq_mul]

/-- A homomorphism on finite residue vectors is freely specified by its values on the basis
vectors when the target is killed by the exponent. -/
def finsuppZModCharacterEquiv (ι : Type*) (n : ℕ) (hn : ∀ a : A, n • a = 0) :
    ((ι →₀ ZMod n) →+ A) ≃+ (ι → A) where
  toFun χ i := χ (Finsupp.single i 1)
  invFun a := Finsupp.liftAddHom fun i => zmodCharacter n (a i) (hn (a i))
  left_inv χ := by
    apply Finsupp.addHom_ext
    intro i b
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
    rw [Finsupp.liftAddHom_apply_single, zmodCharacter_intCast,
      single_intCast_eq_zsmul, map_zsmul]
  right_inv a := by
    funext i
    change Finsupp.liftAddHom (fun j => zmodCharacter n (a j) (hn (a j)))
      (Finsupp.single i 1) = a i
    rw [Finsupp.liftAddHom_apply_single, ← Int.cast_one (R := ZMod n),
      zmodCharacter_intCast, one_zsmul]
  map_add' _ _ := rfl

variable (M : Type*) [CommMonoid M] (ι : Type*)

private theorem nsmul_additive_rootsOfUnity (n : ℕ) (x : Additive (rootsOfUnity n M)) :
    n • x = 0 := by
  change (Additive.toMul x) ^ n = 1
  apply Subtype.ext
  exact (mem_rootsOfUnity n _).mp (Additive.toMul x).property

/-- Kummer characters on finite residue vectors have one root-of-unity coordinate for each
integer basis vector. -/
def kummerCharacterCoordinates (n : ℕ) :
    ((ι →₀ ZMod n) →+ Additive (rootsOfUnity n M)) ≃+ (ι → Additive (rootsOfUnity n M)) :=
  finsuppZModCharacterEquiv ι n (nsmul_additive_rootsOfUnity M n)

/-- Powering by the ratio of the two exponents maps the larger roots of unity to the smaller. -/
def rootsOfUnityPowerMap {m n : ℕ} (h : m ∣ n) : rootsOfUnity n M →* rootsOfUnity m M where
  toFun ζ := ⟨(ζ : Mˣ) ^ (n / m), (mem_rootsOfUnity m _).mpr (by
    rw [← pow_mul, Nat.div_mul_cancel h]
    exact (mem_rootsOfUnity n _).mp ζ.property)⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' a b := Subtype.ext (mul_pow (a : Mˣ) (b : Mˣ) _)

/-- The character transition on the residue model raises each coordinate to the ratio of the
two exponents. -/
def kummerCharacterReduce {m n : ℕ} (h : m ∣ n) (χ : (ι →₀ ZMod n) →+ Additive (rootsOfUnity n M)) :
    (ι →₀ ZMod m) →+ Additive (rootsOfUnity m M) :=
  (kummerCharacterCoordinates M ι m).symm fun i =>
    MonoidHom.toAdditive (rootsOfUnityPowerMap M h) (χ (Finsupp.single i 1))

@[simp] theorem kummerCharacterReduce_single {m n : ℕ} (h : m ∣ n)
    (χ : (ι →₀ ZMod n) →+ Additive (rootsOfUnity n M)) (i : ι) :
    kummerCharacterReduce M ι h χ (Finsupp.single i 1) =
      MonoidHom.toAdditive (rootsOfUnityPowerMap M h) (χ (Finsupp.single i 1)) := by
  change kummerCharacterCoordinates M ι m (kummerCharacterReduce M ι h χ) i = _
  rw [kummerCharacterReduce, AddEquiv.apply_symm_apply]

/-- The character transition is compatible with powering the character value and reducing
the residue divisor. -/
theorem kummerCharacterReduce_comp {m n : ℕ} (h : m ∣ n)
    (χ : (ι →₀ ZMod n) →+ Additive (rootsOfUnity n M)) :
    (kummerCharacterReduce M ι h χ).comp (finsuppZModReduce ι h) =
      (MonoidHom.toAdditive (rootsOfUnityPowerMap M h)).comp χ := by
  apply Finsupp.addHom_ext
  intro i b
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
  rw [single_intCast_eq_zsmul, map_zsmul, map_zsmul]
  apply congrArg (fun a : Additive (rootsOfUnity m M) => z • a)
  change kummerCharacterReduce M ι h χ (finsuppZModReduce ι h (Finsupp.single i 1)) = _
  have hs : finsuppZModReduce ι h (Finsupp.single i 1) = Finsupp.single i 1 := by
    change Finsupp.mapRange (ZMod.castHom h (ZMod m))
      (map_zero (ZMod.castHom h (ZMod m))) (Finsupp.single i 1) = _
    rw [Finsupp.mapRange_single, map_one]
  rw [hs]
  exact kummerCharacterReduce_single M ι h χ i

end Characters
end EValuesFactorization
