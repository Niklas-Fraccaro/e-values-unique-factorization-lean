import EValuesFactorization.ActualScalarEtaleClassification
import EValuesFactorization.ActualScalarRationalFunction
import EValuesFactorization.ActualValueEtaleCriterion
import EValuesFactorization.PurityFromNormalizations
import EValuesFactorization.ScalarCompositumEtale

/-! Scalar composita for the normalizations of the actual scalar localizations. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualScalarNormalizationCoefficients : Algebra k B := exponentialAlgebra.algebra

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On the scalar localization of either actual value ring, a finite
normalization is étale exactly for a finite scalar compositum. The scalar
field in the compositum is canonical inside the extension. -/
theorem HasActualValueStageTower.scalarNormalization_etale_iff_scalarCompositum
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let M := scalarDenominators i
    let R := Localization M
    letI : IsDomain R :=
      IsLocalization.isDomain_of_le_nonZeroDivisors E
        (scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB))
    let F := FractionRing R
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    letI : Algebra K F := ((algebraMap R F).comp (algebraMap K R)).toAlgebra
    ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L],
      letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
      letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
      Algebra.Etale R (integralClosure R L) ↔
        FiniteDimensional K (algebraicClosure K L) ∧
        IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  let M := scalarDenominators i
  let R := Localization M
  let hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB)
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  let F := FractionRing R
  letI : Algebra K R := (scalarFieldMap i).toAlgebra
  letI : Algebra K F := ((algebraMap R F).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  dsimp only
  intro L _ _ _
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B K)
  letI : IsIntegrallyClosed R := h.localization_isIntegrallyClosed M hM
  letI : Module.Finite R (integralClosure R L) := (h.normalization_finite_finitelyPresented hM).1
  obtain ⟨ι, ⟨e⟩⟩ := h.exists_scalarLocalizationRationalFunctionEquiv
  exact (h.scalarModels_essentiallySurjective hUnits).normalization_etale_iff_scalarCompositum e

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Under finite-stage purity, absence of ramification at height-one
primes of the scalar localization characterizes scalar composita. -/
theorem HasActualValueStageTower.scalarNormalization_unramified_iff_scalarCompositum_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : SmoothValueStageHeightOnePurity)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let M := scalarDenominators i
    let R := Localization M
    letI : IsDomain R :=
      IsLocalization.isDomain_of_le_nonZeroDivisors E
        (scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB))
    let F := FractionRing R
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    letI : Algebra K F := ((algebraMap R F).comp (algebraMap K R)).toAlgebra
    ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L],
      letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
      letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
      (∀ Q : PrimeSpectrum (integralClosure R L),
        Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) ↔
        FiniteDimensional K (algebraicClosure K L) ∧
        IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  let M := scalarDenominators (Subalgebra.inclusion hB).toRingHom
  let R := Localization M
  let hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB)
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  dsimp only
  intro L _ _ _
  exact (h.normalization_etale_iff_heightOne_of_purity (S := R) (L := L) hPurity hM).symm.trans
    (h.scalarNormalization_etale_iff_scalarCompositum hUnits L)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Smooth finite-stage purity gives purity over the scalar localization. -/
theorem HasActualValueStageTower.scalarLocalization_heightOnePurity_of_purity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : SmoothValueStageHeightOnePurity) :
    HeightOnePurityForFiniteNormalDomains (Localization (scalarDenominators (Subalgebra.inclusion hB).toRingHom)) := by
  let M := scalarDenominators (Subalgebra.inclusion hB).toRingHom
  let R := Localization M
  let hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB)
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  apply heightOnePurityForFiniteNormalDomains_of_normalizations R
  intro L _ _ _ hUnram
  exact (h.normalization_etale_iff_heightOne_of_purity (S := R) (L := L) hPurity hM).mpr hUnram

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Purity for finite normal domain extensions of the scalar localization
gives its height-one unramifiedness criterion for scalar composita. -/
theorem HasActualValueStageTower.scalarNormalization_unramified_iff_scalarCompositum_of_scalarPurity
    {E : Subalgebra k ℂ} {hB : B ≤ E} [Countable E] (h : HasActualValueStageTower E hB)
    (hPurity : HeightOnePurityForFiniteNormalDomains
      (Localization (scalarDenominators (Subalgebra.inclusion hB).toRingHom)))
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let M := scalarDenominators i
    let R := Localization M
    letI : IsDomain R :=
      IsLocalization.isDomain_of_le_nonZeroDivisors E
        (scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB))
    let F := FractionRing R
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    letI : Algebra K F := ((algebraMap R F).comp (algebraMap K R)).toAlgebra
    ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L],
      letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
      letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
      (∀ Q : PrimeSpectrum (integralClosure R L),
        Q.asIdeal.height = 1 → Algebra.IsUnramifiedAt R Q.asIdeal) ↔
        FiniteDimensional K (algebraicClosure K L) ∧
        IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  let M := scalarDenominators (Subalgebra.inclusion hB).toRingHom
  let R := Localization M
  let hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB)
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  let F := FractionRing R
  dsimp only
  intro L _ _ _
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  letI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite R (integralClosure R L) := (h.normalization_finite_finitelyPresented hM).1
  exact (normalization_etale_iff_heightOne_of_heightOnePurity (L := L) hPurity).symm.trans
    (h.scalarNormalization_etale_iff_scalarCompositum hUnits L)

end

end EValuesFactorization
