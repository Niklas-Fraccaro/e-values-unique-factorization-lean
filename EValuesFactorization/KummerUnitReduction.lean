import EValuesFactorization.FractionDivisorGroup
import EValuesFactorization.RamificationResidueField
import EValuesFactorization.HeightOneFiniteExtension
import EValuesFactorization.NormalizationEtaleCriterion
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! Divisibility of radical classes in extensions unramified in codimension one. -/

namespace EValuesFactorization

open scoped nonZeroDivisors

universe u

set_option maxHeartbeats 850000 in
private theorem integralPrincipalDivisor_at_generator
    {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {r : R} (hr : Irreducible r) (P : Ideal R) [P.IsPrime] (hP : P = Ideal.span {r})
    [IsDiscreteValuationRing (Localization.AtPrime P)]
    (hπ : Irreducible (algebraMap R (Localization.AtPrime P) r))
    (a : R) (ha : a ≠ 0) :
    ∃ m : ℕ, IsDiscreteValuationRing.addVal (Localization.AtPrime P) (algebraMap R _ a) = m ∧
      integralPrincipalDivisor a ⟨Associates.mk r, Associates.irreducible_mk.mpr hr⟩ = m := by
  classical
  let V := Localization.AtPrime P
  let f := algebraMap R V
  let p : PrimeAssociates R := ⟨Associates.mk r, Associates.irreducible_mk.mpr hr⟩
  have hI (i : R) (hi : Irreducible i) :
      ∃ m : ℕ, IsDiscreteValuationRing.addVal V (f i) = m ∧ integralPrincipalDivisor i p = m := by
    by_cases h : Associates.mk i = Associates.mk r
    · obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp h
      refine ⟨1, ?_, ?_⟩
      · have hv : IsDiscreteValuationRing.addVal V (f r) = IsDiscreteValuationRing.addVal V (f i) := by
          rw [← hu, map_mul, IsDiscreteValuationRing.addVal_mul]
          simp only [show f (u : R) = (Units.map f.toMonoidHom u : Vˣ) from rfl,
            IsDiscreteValuationRing.addVal_eq_zero_of_unit, add_zero]
        exact hv.symm.trans (IsDiscreteValuationRing.addVal_uniformizer hπ)
      · rw [integralPrincipalDivisor_of_irreducible hi, show
          (⟨Associates.mk i, Associates.irreducible_mk.mpr hi⟩ : PrimeAssociates R) = p from Subtype.ext h]
        simp
    · have hnot : i ∉ P := by
        rw [hP, Ideal.mem_span_singleton]
        intro hd
        exact h (Associates.mk_eq_mk_iff_associated.mpr (hr.associated_of_dvd hi hd).symm)
      refine ⟨0, ?_, ?_⟩
      · exact IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (IsLocalization.map_units V (⟨i, hnot⟩ : P.primeCompl))
      · rw [integralPrincipalDivisor_of_irreducible hi]
        have hne : (⟨Associates.mk i, Associates.irreducible_mk.mpr hi⟩ : PrimeAssociates R) ≠ p :=
          fun e => h (congrArg Subtype.val e)
        simp [Finsupp.single_apply, hne]
  change ∃ m : ℕ, IsDiscreteValuationRing.addVal V (f a) = m ∧ integralPrincipalDivisor a p = m
  revert ha
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit a ha =>
      intro _
      exact ⟨0, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr (ha.map f),
        by rw [integralPrincipalDivisor_of_isUnit ha]; rfl⟩
  | mul a i ha hi ih =>
      intro _
      obtain ⟨m, hm, hdm⟩ := ih ha
      obtain ⟨j, hj, hdj⟩ := hI i hi
      exact ⟨j + m, by rw [map_mul, IsDiscreteValuationRing.addVal_mul, hj, hm]; norm_cast,
        by rw [integralPrincipalDivisor_mul hi.ne_zero ha, Finsupp.add_apply, hdj, hdm]; norm_cast⟩

/-- Pointwise divisibility of the divisor places the radical class in the image
of the units of the original factorial ring. -/
theorem exists_mul_pow_of_dvd_fractionDivisor
    {R F : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) (u : Fˣ)
    (h : ∀ p : PrimeAssociates R, (n : ℤ) ∣ fractionDivisor R F (Additive.ofMul u) p) :
    ∃ (v : Rˣ) (z : Fˣ), u = Units.map (algebraMap R F).toMonoidHom v * z ^ n := by
  classical
  let d := fractionDivisor R F (Additive.ofMul u)
  choose y hy using h
  let d' : PrimeAssociates R →₀ ℤ := Finsupp.onFinset d.support (fun p => if p ∈ d.support then y p else 0) (by
    intro p hp
    by_contra hn
    exact hp (if_neg hn))
  obtain ⟨v, z, hz⟩ := (fractionDivisor_nsmul_iff R F n (Additive.ofMul u)).mp
    ⟨d', by
      ext p
      change (n : ℤ) * d' p = d p
      by_cases hp : p ∈ d.support
      · simpa only [d', Finsupp.onFinset_apply, if_pos hp] using (hy p).symm
      · simp [d', hp, Finsupp.not_mem_support_iff.mp hp]⟩
  exact ⟨v, z.toMul, congrArg Additive.toMul hz⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 105000 in
private theorem integralPrincipalDivisor_dvd_of_unramified
    {R F L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L] [Algebra R L]
    [IsScalarTower R F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hChar : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → CharZero P.ResidueField)
    (hUnram : heightOneRamificationPrimes R (integralClosure R L) = ∅)
    (n : ℕ) (hn : 0 < n) {a : R} (ha : a ≠ 0) {θ : L} (hθ : θ ^ n = algebraMap R L a) :
    ∀ p : PrimeAssociates R, (n : ℤ) ∣ integralPrincipalDivisor a p := by
  rintro ⟨p, hp⟩
  obtain ⟨r, rfl⟩ := Associates.mk_surjective p
  have hr := Associates.irreducible_mk.mp hp
  have hrp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr
  let P : Ideal R := Ideal.span {r}
  letI : P.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hrp
  have hP : P.height = 1 := height_span_singleton_of_prime hrp
  let D := integralClosure R L
  letI : IsIntegrallyClosed R := inferInstance
  letI : Module.Finite R D := IsIntegralClosure.finite R F L D
  have hj : Function.Injective (algebraMap R D) := normalization_algebraMap_injective (K := F)
  have hker : RingHom.ker (algebraMap R D) ≤ P := by
    rw [(RingHom.ker_eq_bot_iff_eq_zero (algebraMap R D)).mpr
      (fun x hx => hj (hx.trans (map_zero _).symm))]
    exact bot_le
  obtain ⟨Q, _, hQ, hOver⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal D) hker
  letI : Q.IsPrime := hQ
  letI : Q.LiesOver P := ⟨hOver.symm⟩
  let V := Localization.AtPrime P
  let W := Localization.AtPrime Q
  letI : IsDiscreteValuationRing V := isDVR_at_height_one P hP
  letI : IsDiscreteValuationRing W := normalization_isDVR_liesOver (K := F) P Q hP
  letI : CharZero P.ResidueField := hChar P hP
  have hQh := height_one_of_liesOver_integral hj P Q hP
  have hUn : Algebra.IsUnramifiedAt R Q := by
    apply Classical.byContradiction
    intro hnQ
    have h : (⟨Q, hQ⟩ : PrimeSpectrum D) ∈ heightOneRamificationPrimes R D := ⟨hQh, hnQ⟩
    rw [hUnram] at h
    exact h
  let π := algebraMap R V r
  have hπ : Irreducible π := irreducible_localize_squarefree_of_prime_dvd hrp
    hr.squarefree (dvd_refl r) P rfl
  have hIdx := (isUnramifiedAt_iff_addVal_uniformizer_of_integral hj P Q hπ).mp hUn
  let f := Localization.localRingHom P Q (algebraMap R D) Ideal.LiesOver.over
  let y : D := ⟨θ, IsIntegral.of_pow hn (by rw [hθ]; exact isIntegral_algebraMap)⟩
  have hy : y ^ n = algebraMap R D a := Subtype.ext hθ
  have hy' : (algebraMap D W y) ^ n = f (algebraMap R V a) := by
    rw [← map_pow, hy]
    exact (Localization.localRingHom_to_map P Q (algebraMap R D) Ideal.LiesOver.over a).symm
  have haV : (algebraMap R V a) ≠ 0 := (map_ne_zero_iff _ (IsLocalization.injective V P.primeCompl_le_nonZeroDivisors)).mpr ha
  obtain ⟨m, hm, hDiv⟩ := dvr_addVal_dvd_of_pow_eq_map f hπ haV hIdx n hn hy'
  obtain ⟨j, hjVal, hD⟩ := integralPrincipalDivisor_at_generator hr P rfl hπ a ha
  have hmj : m = j := by exact_mod_cast hm.symm.trans hjVal
  rw [hD, ← hmj]
  exact_mod_cast hDiv

set_option maxHeartbeats 1200000 in
/-- In a finite extension unramified in codimension one, any base-field unit
having a radical in the extension is a power times a unit of the factorial base. -/
theorem exists_mul_pow_of_radical_unramified
    {R F L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L] [Algebra R L]
    [IsScalarTower R F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hChar : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 → CharZero P.ResidueField)
    (hUnram : heightOneRamificationPrimes R (integralClosure R L) = ∅)
    (n : ℕ) (hn : 0 < n) (u : Fˣ) {θ : L} (hθ : θ ^ n = algebraMap F L (u : F)) :
    ∃ (v : Rˣ) (z : Fˣ), u = Units.map (algebraMap R F).toMonoidHom v * z ^ n := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj R⁰ (u : F)
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at h
    exact (mul_ne_zero u.ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.property))) h
  let c : R := a * (b : R) ^ (n - 1)
  have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (mem_nonZeroDivisors_iff_ne_zero.mp b.property))
  have hSucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcF : algebraMap R F c = (u : F) * algebraMap R F b ^ n := by
    rw [map_mul, map_pow, ← h, mul_assoc, mul_comm (algebraMap R F b) _,
      ← pow_succ, hSucc]
  have hcL : (θ * algebraMap R L b) ^ n = algebraMap R L c := by
    rw [mul_pow, hθ, IsScalarTower.algebraMap_apply R F L c, hcF, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply R F L]
  let w := fractionUnitOfNonzero R F ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc⟩
  let d := fractionUnitOfNonzero R F b
  have hw : w = u * d ^ n := Units.ext hcF
  obtain ⟨v, z, hz⟩ := exists_mul_pow_of_dvd_fractionDivisor n w (by
    intro p
    rw [fractionDivisor_ofNonzero]
    exact integralPrincipalDivisor_dvd_of_unramified (F := F) hChar hUnram n hn hc hcL p)
  refine ⟨v, z / d, ?_⟩
  rw [div_pow, ← mul_div_assoc, ← hz, hw]
  simp

end EValuesFactorization
