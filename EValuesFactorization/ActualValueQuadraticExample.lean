import EValuesFactorization.ActualValueDVR
import EValuesFactorization.ActualValueNormalizationStages
import EValuesFactorization.EtaleNormalizationChart
import EValuesFactorization.UniformizerRadicalChart
import Mathlib.FieldTheory.KummerPolynomial

/-! The height-one prime and nonsquare in the quadratic example over an actual value field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors
open Polynomial

local notation "k₀" => WideE.AlgebraicComplex

local instance valueQuadraticField : Field k₀ := inferInstance
local instance valueQuadraticScalars : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private theorem HasActualValueStageTower.exists_initial_splitExhaustion
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ T : SplitValueStageExhaustion A, (∀ n, IsNoetherianRing (T.stage n)) ∧
      ((T.initial (LaurentPolynomial.T 1) : A) : ℂ) = Complex.exp 1 := by
  letI : Algebra exponentialAlgebra A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let hF := V.factors.factor_geometricallyFactorial
  refine ⟨T.splitExhaustion hF, fun n => ?_, ?_⟩
  · letI : Algebra.FiniteType k₀ (T.stage n) := T.stage_finiteType hF n
    exact Algebra.FiniteType.isNoetherianRing k₀ (T.stage n)
  · exact (congrArg (fun z : A => (z : ℂ)) T.initialEquiv_T_one).trans
      (congrArg (fun z : A => (z : ℂ)) (V.chart.commutes (exponentialValue 1)))

/-- The value `exp(1) - 1` is a uniformizer at a height-one prime of the actual value ring. -/
theorem HasActualValueStageTower.exists_height_one_prime_exp_one_sub_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A), (x : ℂ) = Complex.exp 1 - 1 ∧ Q.asIdeal.height = 1 ∧
      Irreducible (algebraMap A (Localization.AtPrime Q.asIdeal) x) := by
  obtain ⟨T, hN, hT⟩ := h.exists_initial_splitExhaustion
  let t : LaurentPolynomial k₀ := LaurentPolynomial.T 1 - 1
  let p := T.initial t
  have hp : Prime p := by
    letI : UniqueFactorizationMonoid (T.stage 0) := T.factorial 0
    have ht : Irreducible t := by simpa [t] using (laurentPrime_T_sub_C (1 : k₀ˣ)).irreducible
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp ((MulEquiv.irreducible_iff T.initial.toMulEquiv).mpr ht)
  obtain ⟨Q, hQ, _, hπ⟩ := T.exists_height_one_prime_uniformizer hN 0 hp
  refine ⟨p, Q, ?_, hQ, hπ⟩
  change (((T.initial (LaurentPolynomial.T 1 - 1) : T.stage 0) : A) : ℂ) = _
  rw [map_sub, map_one]
  change ((T.initial (LaurentPolynomial.T 1) : A) : ℂ) - 1 = _
  rw [hT]

/-- At the chosen height-one prime, the normalized additive valuation of `exp(1) - 1` is one. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_addVal_eq_one
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (hQ : Q.asIdeal.height = 1),
      (x : ℂ) = Complex.exp 1 - 1 ∧
      letI := h.isDVR_at_height_one Q.asIdeal hQ
      IsDiscreteValuationRing.addVal (Localization.AtPrime Q.asIdeal)
        (algebraMap A (Localization.AtPrime Q.asIdeal) x) = 1 := by
  obtain ⟨x, Q, hx, hQ, hp⟩ := h.exists_height_one_prime_exp_one_sub_one
  letI := h.isDVR_at_height_one Q.asIdeal hQ
  exact ⟨x, Q, hQ, hx, IsDiscreteValuationRing.addVal_uniformizer hp⟩

/-- A principal uniformizer for a height-one DVR cannot be a square in its fraction field. -/
private theorem not_isSquare_uniformizer {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {u : R} (hu : Irreducible u) : ¬ IsSquare (algebraMap R K u) := by
  rintro ⟨y, hy⟩
  have hyI : IsIntegral R y := IsIntegral.of_pow (by decide : 0 < (2 : ℕ)) (by
    rw [pow_two, ← hy]
    exact isIntegral_algebraMap)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hyI
  have huz : u = z * z := (IsFractionRing.injective R K) (by rw [map_mul, hz, hy])
  have hunit := (hu.isUnit_or_isUnit huz).elim id id
  exact hu.not_isUnit (huz.symm ▸ hunit.mul hunit)

/-- The scalar `exp(1) - 1` is a nonsquare in the actual fraction field. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_nonsquare
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ x : A, (x : ℂ) = Complex.exp 1 - 1 ∧ ¬ IsSquare (algebraMap A (FractionRing A) x) := by
  obtain ⟨x, Q, hx, hQ, hp⟩ := h.exists_height_one_prime_exp_one_sub_one
  let L := Localization.AtPrime Q.asIdeal
  letI : IsDiscreteValuationRing L := h.isDVR_at_height_one Q.asIdeal hQ
  refine ⟨x, hx, ?_⟩
  rw [IsScalarTower.algebraMap_apply A L (FractionRing A)]
  exact not_isSquare_uniformizer (R := L) (K := FractionRing A) hp

/-- The quadratic polynomial for the example is irreducible over the actual value field. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ x : A, (x : ℂ) = Complex.exp 1 - 1 ∧ Irreducible
      ((Polynomial.X : Polynomial (FractionRing A)) ^ 2 - Polynomial.C (algebraMap A (FractionRing A) x)) := by
  obtain ⟨x, hx, hn⟩ := h.exists_exp_one_sub_one_nonsquare
  refine ⟨x, hx, X_pow_sub_C_irreducible_of_prime Nat.prime_two fun y hy => ?_⟩
  exact hn ⟨y, hy.symm.trans (pow_two y)⟩

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The quadratic extension uses the same radical as the uniformizer of the
chosen height-one prime. Its degree over the actual fraction field is two. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic_extension
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (_ : Q.asIdeal.height = 1),
      (x : ℂ) = Complex.exp 1 - 1 ∧ Irreducible (algebraMap A (Localization.AtPrime Q.asIdeal) x) ∧
      let F := FractionRing A
      let f := (X : F[X]) ^ 2 - C (algebraMap A F x)
      ∃ (hf : Irreducible f), letI : Fact (Irreducible f) := ⟨hf⟩
        Module.finrank F (AdjoinRoot f) = 2 ∧
        AdjoinRoot.root f ^ 2 = algebraMap F (AdjoinRoot f) (algebraMap A F x) := by
  obtain ⟨x, Q, hx, hQ, hπ⟩ := h.exists_height_one_prime_exp_one_sub_one
  let F := FractionRing A
  let f := (X : F[X]) ^ 2 - C (algebraMap A F x)
  obtain ⟨y, hy, hirr⟩ := h.exists_exp_one_sub_one_quadratic
  have hxy : y = x := Subtype.ext (hy.trans hx.symm)
  subst y
  have hf : Irreducible f := hirr
  letI : Fact (Irreducible f) := ⟨hf⟩
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hrank : Module.finrank F (AdjoinRoot f) = 2 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hm).basis]
    change Fintype.card (Fin f.natDegree) = 2
    rw [Fintype.card_fin, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨x, Q, hQ, hx, hπ, hf, hrank, ?_⟩
  have hroot := (AdjoinRoot.aeval_eq (f := f) f).trans (AdjoinRoot.mk_self)
  simpa only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hroot

/-- The monic quadratic chart at a uniformizer, with normalized index two. -/
def HasQuadraticUniformizerChart {R : Type} [CommRing R] (π : R) : Prop :=
  let f : R[X] := X ^ 2 - C π
  ∃ (hD : IsDomain (AdjoinRoot f)), letI := hD
    ∃ (hDVR : IsDiscreteValuationRing (AdjoinRoot f)), letI := hDVR
      IsDiscreteValuationRing.addVal (AdjoinRoot f) (algebraMap R (AdjoinRoot f) π) = 2

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- In the quadratic example the monic chart over the chosen prime is a DVR
whose ramification index is two. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic_localChart
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} (h : HasActualValueStageTower A hB) :
    ∃ (x : A) (Q : PrimeSpectrum A) (_ : Q.asIdeal.height = 1), (x : ℂ) = Complex.exp 1 - 1 ∧
      HasQuadraticUniformizerChart (algebraMap A (Localization.AtPrime Q.asIdeal) x) := by
  obtain ⟨x, Q, hQ, hx, hπ, hg, _⟩ := h.exists_exp_one_sub_one_quadratic_extension
  let R := Localization.AtPrime Q.asIdeal
  letI : CommRing R := inferInstanceAs (CommRing (Localization.AtPrime Q.asIdeal))
  let F := FractionRing A
  let π := algebraMap A R x
  let f := (X : R[X]) ^ 2 - C π
  letI : IsDiscreteValuationRing R := h.isDVR_at_height_one Q.asIdeal hQ
  letI : IsScalarTower (↥A) R F :=
    IsLocalization.localization_isScalarTower_of_submonoid_le R F Q.asIdeal.primeCompl (↥A)⁰
      Q.asIdeal.primeCompl_le_nonZeroDivisors
  have hmap : algebraMap R F π = algebraMap A F x := (IsScalarTower.algebraMap_apply (↥A) R F x).symm
  have hf : Irreducible (f.map (algebraMap R F)) := by
    rw [show f = (X : R[X]) ^ 2 - C π from rfl, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, hmap]
    exact hg
  letI : Fact (Irreducible (f.map (algebraMap R F))) := ⟨hf⟩
  letI hD : IsDomain (AdjoinRoot f) := Function.Injective.isDomain (adjoinRootGenericMap (K := F) f)
    (adjoinRootGenericMap_injective f (monic_X_pow_sub_C _ (by decide)))
  obtain ⟨hDVR, _, hVal⟩ := dvr_adjoinRoot_uniformizer_radical (K := F) π hπ 2 (by decide)
  exact ⟨x, Q, hQ, hx, ⟨hD, hDVR, hVal⟩⟩

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The quadratic extension of the actual value field is unramified at
every upper prime whose contraction avoids the nonzero exponential scalars. -/
theorem HasActualValueStageTower.exists_exp_one_sub_one_quadratic_horizontal
    {A : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ A} [Countable A] (h : HasActualValueStageTower A hB) :
    ∃ (x : A), (x : ℂ) = Complex.exp 1 - 1 ∧
      ∃ (L : Type) (_ : Field L) (_ : Algebra (FractionRing A) L) (_ : Algebra A L)
        (_ : IsScalarTower A (FractionRing A) L) (θ : L),
        Module.finrank (FractionRing A) L = 2 ∧ θ ^ 2 = algebraMap A L x ∧
          ∀ (q : Ideal (integralClosure A L)) [q.IsPrime],
            (∀ b : exponentialAlgebra, b ≠ 0 → Subalgebra.inclusion hB b ∉ q.under A) →
            Algebra.IsUnramifiedAt A q := by
  obtain ⟨x, Q, hQ, hx, hπ, hf, _⟩ := h.exists_exp_one_sub_one_quadratic_extension
  have hx0 : x ≠ 0 := fun h0 => hπ.ne_zero (by rw [h0, map_zero])
  let F := FractionRing A
  let R := Localization.Away x
  let M := Submonoid.powers x
  have hM : M ≤ A⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors hx0
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (S := R) A hM
  letI : IsIntegrallyClosed R := h.localization_isIntegrallyClosed M hM
  letI : Algebra k₀ R := ((algebraMap A R).comp (algebraMap k₀ A)).toAlgebra
  have hUnitF : IsUnit (algebraMap A F x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hx0)
  letI : Algebra R F := (IsLocalization.Away.lift x hUnitF).toAlgebra
  letI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq x hUnitF a).symm
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R F
  letI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective A F)
  let u := (IsLocalization.Away.algebraMap_isUnit (S := R) x).unit
  have hu : (u : R) = algebraMap A R x := (IsLocalization.Away.algebraMap_isUnit (S := R) x).unit_spec
  obtain ⟨L, hL, hFL, hAL, hTower, θ, hRank, hθ, hUnram⟩ :=
    exists_radicalExtension_unramifiedOn_localization (k := k₀) (A := ↥A) (R := R) (K := F)
      M 2 (by decide) x u hu hf
  letI : Field L := hL
  letI : Algebra F L := hFL
  letI : Algebra A L := hAL
  letI : IsScalarTower A F L := hTower
  refine ⟨x, hx, L, hL, hFL, hAL, hTower, θ, hRank, hθ, ?_⟩
  intro q _ hq
  apply hUnram q
  rintro y ⟨_, ⟨n, rfl⟩, rfl⟩
  change algebraMap A (integralClosure A L) (x ^ n) ∉ q
  rw [map_pow]
  intro hm
  have hEq : Subalgebra.inclusion hB (exponentialValue 1 - 1) = x := Subtype.ext hx.symm
  have hne : (exponentialValue 1 - 1 : exponentialAlgebra) ≠ 0 := fun h0 => hx0 <| by
    rw [← hEq, h0, map_zero]
  apply hq (exponentialValue 1 - 1) hne
  rw [hEq]
  exact (show q.IsPrime from inferInstance).mem_of_pow_mem n hm

end

end EValuesFactorization
