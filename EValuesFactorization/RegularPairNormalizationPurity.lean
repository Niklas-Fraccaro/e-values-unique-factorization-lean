import EValuesFactorization.FreeNormalizationPurity
import EValuesFactorization.RegularPairModuleFreeness
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! Purity for a finite normalization at a local ring with two regular parameters. -/

namespace EValuesFactorization

noncomputable section

open Polynomial
open scoped Pointwise

/-- The two fractions of a module element along a regular pair have a
common numerator before localization. -/
theorem exists_common_value_of_regularPair
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {x y : R} {a b : M}
    (hx : IsSMulRegular M x) (hy : IsSMulRegular (M ⧸ (x • (⊤ : Submodule R M))) y)
    (m n : ℕ) (h : y ^ m • a = x ^ n • b) :
    ∃ c : M, a = x ^ n • c ∧ b = y ^ m • c := by
  let Q := x • (⊤ : Submodule R M)
  let q := Q.mkQ
  induction n generalizing a with
  | zero => exact ⟨a, by simp, by simpa only [pow_zero, one_smul] using h.symm⟩
  | succ n ih =>
    have hq : q (x • (x ^ n • b)) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr ⟨x ^ n • b, Submodule.mem_top, rfl⟩
    have hqa : q a = 0 := by
      apply hy.pow m
      change y ^ m • q a = y ^ m • (0 : M ⧸ Q)
      rw [smul_zero, ← map_smul, h, pow_succ', mul_smul, hq]
    obtain ⟨c, _, hc⟩ := (Submodule.Quotient.mk_eq_zero Q).mp hqa
    change x • c = a at hc
    have hc' : y ^ m • c = x ^ n • b := by
      apply hx
      change x • (y ^ m • c) = x • (x ^ n • b)
      rw [← hc, pow_succ', mul_smul] at h
      simpa only [smul_smul, mul_comm x (y ^ m)] using h
    obtain ⟨d, hd, hb⟩ := ih hc'
    exact ⟨d, by rw [← hc, hd, pow_succ', mul_smul], hb⟩

private theorem regularPair_cancel_powers
    {R : Type*} [CommRing R] [IsDomain R] {x y a b : R}
    (hx : x ≠ 0) (hy : IsSMulRegular (R ⧸ Ideal.span ({x} : Set R)) y)
    (m n : ℕ) (h : y ^ m * a = x ^ n * b) : x ^ n ∣ a := by
  have hQ : x • (⊤ : Submodule R R) = (Ideal.span ({x} : Set R) : Submodule R R) := by
    ext r
    change r ∈ x • (⊤ : Submodule R R) ↔ r ∈ Ideal.span ({x} : Set R)
    rw [Ideal.mem_span_singleton]
    change (∃ z, z ∈ (⊤ : Submodule R R) ∧ x * z = r) ↔ x ∣ r
    simp only [Submodule.mem_top, true_and, dvd_def]
    exact exists_congr fun _ => eq_comm
  have hy' : IsSMulRegular (R ⧸ (x • (⊤ : Submodule R R))) y := hQ.symm ▸ hy
  have hx' : IsSMulRegular R x := by
    intro a b hab
    exact mul_left_cancel₀ hx hab
  obtain ⟨c, hc, _⟩ := exists_common_value_of_regularPair (M := R) hx' hy' m n h
  exact ⟨c, hc⟩

private theorem minpoly_mul_scalar_eq_scaleRoots
    {K L : Type*} [Field K] [Field L] [Algebra K L] (z : L) {c : K} (hc : c ≠ 0)
    (hz : IsIntegral K z) :
    minpoly K (algebraMap K L c * z) = (minpoly K z).scaleRoots c := by
  symm
  apply minpoly.unique' K (algebraMap K L c * z) ((monic_scaleRoots_iff c).mpr (minpoly.monic hz))
    (scaleRoots_aeval_eq_zero (minpoly.aeval K z))
  intro q hq
  by_cases h0 : q = 0
  · exact Or.inl h0
  right
  intro hRoot
  have hBack := scaleRoots_aeval_eq_zero (r := c⁻¹) hRoot
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hBack
  have hdvd := minpoly.dvd K z hBack
  have hle := degree_le_of_dvd hdvd (scaleRoots_ne_zero h0 c⁻¹)
  rw [degree_scaleRoots] at hle hq
  exact (not_le_of_gt hq) hle

private theorem integral_of_regularPair_multiples
    {R K L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hreg : IsSMulRegular (R ⧸ Ideal.span ({x} : Set R)) y) (z : L)
    (hX : IsIntegral R (algebraMap R L x * z)) (hY : IsIntegral R (algebraMap R L y * z)) :
    IsIntegral R z := by
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have hfL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp hf
  letI : NoZeroSMulDivisors R L := ⟨fun {a b} h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h => hfL (h.trans (map_zero _).symm)) id⟩
  let P := minpoly K z
  have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hCoeff (r : R) (hr : r ≠ 0) (hInt : IsIntegral R (algebraMap R L r * z)) (i : ℕ) :
      ∃ a : R, f a = P.coeff i * f r ^ (P.natDegree - i) := by
    have hmin : P.scaleRoots (f r) = (minpoly R (algebraMap R L r * z)).map f := by
      rw [← minpoly_mul_scalar_eq_scaleRoots z ((map_ne_zero_iff f hf).mpr hr) hz,
        show algebraMap K L (f r) = algebraMap R L r from (IsScalarTower.algebraMap_apply R K L r).symm]
      exact minpoly.isIntegrallyClosed_eq_field_fractions' (K := K) hInt
    refine ⟨(minpoly R (algebraMap R L r * z)).coeff i, ?_⟩
    have he := congrArg (fun Q : K[X] => Q.coeff i) hmin
    exact (coeff_map f i).symm.trans (he.symm.trans (coeff_scaleRoots P (f r) i))
  have hLift : P ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts P).mpr fun i => by
    obtain ⟨a, ha⟩ := hCoeff x hx hX i
    obtain ⟨b, hb⟩ := hCoeff y hy hY i
    let m := P.natDegree - i
    have hEq : y ^ m * a = x ^ m * b := by
      apply hf
      simp only [map_mul, map_pow, ha, hb, m]
      ring
    obtain ⟨c, hc⟩ := regularPair_cancel_powers hx hreg m m hEq
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero m ((map_ne_zero_iff f hf).mpr hx)) ?_⟩
    rw [hc, map_mul, map_pow] at ha
    exact ha.trans (mul_comm _ _)
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts P).mp hLift
  have hm : (q.map f).Monic := hq.symm ▸ minpoly.monic hz
  refine ⟨q, hf.monic_map_iff.mpr hm, ?_⟩
  have he : aeval z P = 0 := minpoly.aeval K z
  rwa [← hq, aeval_map_algebraMap] at he

/-- A regular pair on a normal domain remains regular on its integral
closure in a finite field extension. -/
theorem integralClosure_regularPair
    {R K L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hreg : IsSMulRegular (R ⧸ Ideal.span ({x} : Set R)) y) :
    IsSMulRegular (integralClosure R L) x ∧
      IsSMulRegular ((integralClosure R L) ⧸ (x • (⊤ : Submodule R (integralClosure R L)))) y := by
  let D := integralClosure R L
  have hxL : algebraMap R L x ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hx)
  have hxD : IsSMulRegular D x := by
    intro a b h
    apply Subtype.ext
    apply mul_left_cancel₀ hxL
    have h' := congrArg Subtype.val h
    change x • (a : L) = x • (b : L) at h'
    simpa only [Algebra.smul_def] using h'
  let Q : Submodule R D := x • (⊤ : Submodule R D)
  have hyD : IsSMulRegular (D ⧸ Q) y := by
    rw [isSMulRegular_iff_smul_eq_zero_imp_eq_zero]
    intro u hu
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Q u
    have hmem : y • b ∈ Q := (Submodule.Quotient.mk_eq_zero Q).mp
      ((Submodule.Quotient.mk_smul Q y b).trans hu)
    obtain ⟨a, _, ha⟩ := hmem
    have hxy : algebraMap R L x * (a : L) = algebraMap R L y * (b : L) := by
      have h := congrArg Subtype.val ha
      change x • (a : L) = y • (b : L) at h
      simpa only [Algebra.smul_def] using h
    let z := (b : L) / algebraMap R L x
    have hzX : algebraMap R L x * z = (b : L) := by
      rw [mul_comm, div_mul_cancel₀ _ hxL]
    have hzY : algebraMap R L y * z = (a : L) := by
      change algebraMap R L y * ((b : L) / algebraMap R L x) = (a : L)
      rw [← mul_div_assoc, ← hxy, mul_comm (algebraMap R L x), mul_div_cancel_right₀ _ hxL]
    have hz := integral_of_regularPair_multiples (K := K) hx hy hreg z
      (hzX.symm ▸ b.property) (hzY.symm ▸ a.property)
    refine (Submodule.Quotient.mk_eq_zero Q).mpr ⟨⟨z, hz⟩, Submodule.mem_top, Subtype.ext ?_⟩
    change x • z = (b : L)
    simpa only [Algebra.smul_def] using hzX
  exact ⟨hxD, hyD⟩

set_option maxHeartbeats 1400000 in
/-- For a noetherian local factorial domain, two nonzero generators of the
maximal ideal give purity when the second generator is regular modulo
the first. The same pair is regular on the finite normalization. -/
theorem finiteStageHeightOnePurity_of_regularParameterPair
    {R K L : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {x y : R}
    (hspan : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R)
    (hx : x ≠ 0) (hy : y ≠ 0) (hreg : IsSMulRegular (R ⧸ Ideal.span ({x} : Set R)) y) :
    FiniteStageHeightOnePurity R (integralClosure R L) := by
  let D := integralClosure R L
  letI : Module.Finite R D := IsIntegralClosure.finite R K L D
  letI : Module.FinitePresentation R D := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R D
    exact Module.finitePresentation_of_surjective f hf (IsNoetherian.noetherian _)
  obtain ⟨hxD, hyD⟩ := integralClosure_regularPair (K := K) (L := L) hx hy hreg
  letI : Module.Free R D := free_of_maximalIdeal_generated_by_regularPair hspan hxD hyD
  exact finiteStageHeightOnePurity_of_free_integralClosure (K := K)

set_option maxHeartbeats 1400000 in
/-- A finite normalization over a noetherian local factorial domain
with at most two generators of the maximal ideal satisfies height-one purity. -/
theorem finiteStageHeightOnePurity_of_two_generators_maximalIdeal
    {R K L : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {x y : R}
    (hspan : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R) :
    FiniteStageHeightOnePurity R (integralClosure R L) := by
  by_cases hPrincipal : (IsLocalRing.maximalIdeal R).IsPrincipal
  · letI : IsPrincipalIdealRing R :=
      ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 0).mp hPrincipal
    exact finiteStageHeightOnePurity_of_pid_integralClosure (K := K)
  have hx : x ≠ 0 := by
    rintro rfl
    apply hPrincipal
    exact ⟨⟨y, by rw [Ideal.submodule_span_eq, ← hspan, Ideal.span_insert,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]⟩⟩
  have hy : y ≠ 0 := by
    rintro rfl
    apply hPrincipal
    exact ⟨⟨x, by rw [Ideal.submodule_span_eq, ← hspan, Set.pair_comm, Ideal.span_insert,
      Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]⟩⟩
  have hp {p : R} (hpx : p ∣ x) (hpy : p ∣ y) : ¬ Prime p := by
    intro hp
    let I := Ideal.span ({p} : Set R)
    have hI : I ≠ ⊤ := fun ht => hp.not_unit (Ideal.span_singleton_eq_top.mp ht)
    have hle : IsLocalRing.maximalIdeal R ≤ I := by
      rw [← hspan, Ideal.span_le]
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Ideal.mem_span_singleton.mpr hpx
      · rw [Set.mem_singleton_iff.mp ha]
        exact Ideal.mem_span_singleton.mpr hpy
    exact hPrincipal ⟨⟨p, le_antisymm hle (IsLocalRing.le_maximalIdeal hI)⟩⟩
  let I := Ideal.span ({x} : Set R)
  have hreg : IsSMulRegular (R ⧸ I) y := by
    rw [isSMulRegular_iff_smul_eq_zero_imp_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (Ideal.Quotient.mk I y) * (Ideal.Quotient.mk I c) = 0 at ha
    rw [← map_mul] at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hx @hp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  exact finiteStageHeightOnePurity_of_regularParameterPair (K := K) hspan hx hy hreg

end

end EValuesFactorization
