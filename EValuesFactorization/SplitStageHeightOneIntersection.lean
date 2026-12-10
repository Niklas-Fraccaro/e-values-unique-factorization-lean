import EValuesFactorization.SplitStageHeightOnePrimes
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! The height-one local rings of a factorial split exhaustion detect divisibility. -/

namespace EValuesFactorization.SplitValueStageExhaustion

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] (T : SplitValueStageExhaustion R)

include T in
/-- Divisibility in the union is detected by its height-one local rings. -/
theorem dvd_of_height_one_localizations {a b : R} (hb : b ≠ 0)
    (h : ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 →
      algebraMap R (Localization.AtPrime Q) b ∣ algebraMap R (Localization.AtPrime Q) a) : b ∣ a := by
  classical
  obtain ⟨i, hi⟩ := T.cover a
  obtain ⟨j, hj⟩ := T.cover b
  let A := T.stage (max i j)
  let x : A := ⟨a, T.monotone (le_max_left i j) hi⟩
  let y : A := ⟨b, T.monotone (le_max_right i j) hj⟩
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨x', y', hx', hy', hgcd⟩ := extract_gcd x y
  have gy : (gcd x y : A) ≠ 0 := by
    intro hg
    exact hb (congrArg (fun z : A => (z : R)) (hy'.trans (by rw [hg, zero_mul])))
  have hy₀ : y' ≠ 0 := by
    intro hy
    exact hb (congrArg (fun z : A => (z : R)) (hy'.trans (by rw [hy, mul_zero])))
  by_cases hu : IsUnit y'
  · have hd : y ∣ x := calc
      y = gcd x y * y' := hy'
      _ ∣ gcd x y * x' := mul_dvd_mul_left _ hu.dvd
      _ = x := hx'.symm
    exact map_dvd A.subtype hd
  exfalso
  obtain ⟨p, hp, hpy⟩ := WfDvdMonoid.exists_irreducible_factor hu hy₀
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let P : Ideal A := Ideal.span {p}
  letI : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp'
  obtain ⟨Q, hQ, hQheight, hcomp⟩ := T.exists_limit_height_one_prime_over (max i j) P
    (height_span_singleton_of_prime hp')
  letI : Q.IsPrime := hQ
  let f := (algebraMap R (Localization.AtPrime Q)).comp A.subtype
  have hdiv : f y ∣ f x := h Q hQheight
  have hgy : f (gcd x y) ≠ 0 := by
    intro hz
    exact gy (Subtype.ext ((IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors)
      (hz.trans (map_zero (algebraMap R (Localization.AtPrime Q))).symm)))
  have hdiv' : f y' ∣ f x' := by
    apply (mul_dvd_mul_iff_left hgy).mp
    calc
      f (gcd x y) * f y' = f y := (map_mul f _ _).symm.trans (congrArg f hy'.symm)
      _ ∣ f x := hdiv
      _ = f (gcd x y) * f x' := (congrArg f hx').trans (map_mul f _ _)
  have hpyQ : (y' : R) ∈ Q := by
    change y' ∈ Q.comap A.subtype
    rw [hcomp]
    exact Ideal.mem_span_singleton.mpr hpy
  have hpxQ : (x' : R) ∉ Q := by
    intro hmem
    change x' ∈ Q.comap A.subtype at hmem
    rw [hcomp] at hmem
    exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_gcd (Ideal.mem_span_singleton.mp hmem) hpy) hgcd)
  let huₓ := IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (x' : R)
  let huᵧ := IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q (y' : R)
  exact huᵧ.mp (isUnit_of_dvd_unit hdiv' (huₓ.mpr hpxQ)) hpyQ

include T in
/-- The value ring inside its fraction field is the intersection of its embedded height-one local rings. -/
theorem mem_fractionRange_iff_height_one (z : FractionRing R) :
    z ∈ Set.range (algebraMap R (FractionRing R)) ↔
      ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 →
        z ∈ Set.range (algebraMap (Localization.AtPrime Q) (FractionRing R)) := by
  constructor
  · rintro ⟨a, rfl⟩ Q _ _
    exact ⟨algebraMap R (Localization.AtPrime Q) a, (IsScalarTower.algebraMap_apply R _ _ a).symm⟩
  · intro h
    obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
    have hab := IsLocalization.mk'_spec (FractionRing R) a b
    have hdiv := T.dvd_of_height_one_localizations (a := a) (b := (b : R))
      (nonZeroDivisors.coe_ne_zero b) (fun Q _ hQ => by
      obtain ⟨x, hx⟩ := h Q hQ
      let L := Localization.AtPrime Q
      let f := algebraMap L (FractionRing R)
      refine ⟨x, (IsFractionRing.injective L (FractionRing R)) ?_⟩
      rw [map_mul, ← IsScalarTower.algebraMap_apply R L _ a,
        ← IsScalarTower.algebraMap_apply R L _ (b : R), hx]
      exact hab.symm.trans (mul_comm _ _))
    obtain ⟨c, hc⟩ := hdiv
    exact ⟨c, IsLocalization.eq_mk'_of_mul_eq (mul_comm _ _ |>.trans hc.symm)⟩

end EValuesFactorization.SplitValueStageExhaustion
