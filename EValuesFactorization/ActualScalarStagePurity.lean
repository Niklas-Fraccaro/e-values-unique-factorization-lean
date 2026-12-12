import EValuesFactorization.ActualStagePurity
import EValuesFactorization.NormalizationStageExhaustion
import EValuesFactorization.PurityFromNormalizations
import EValuesFactorization.ScalarCoordinateStageNormality

/-! Purity after the full exponential coefficient field is inverted. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

private theorem scalarCoordinateFactorial_of_equiv
    {k K A B : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]
    [CommRing B] [IsDomain B]
    (hA : GeometricallyFactorial k A) (e : (K ⊗[k] A) ≃+* B) :
    UniqueFactorizationMonoid B := by
  letI : IsDomain (K ⊗[k] A) := Function.Injective.isDomain e.toRingHom e.injective
  exact e.toMulEquiv.uniqueFactorizationMonoid (hA.factorial K)

section ScalarCoordinates

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The finite scalar coordinate stages satisfy purity over any countable
characteristic-zero extension of the coefficient field. -/
theorem SemisimpleTensorCoordinates.finiteCoordinate_scalarExtension_heightOnePurity
    {k K C J : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [CharZero K] [Countable K] [Algebra k K]
    [CommRing C] [Algebra k C] (F : SemisimpleTensorCoordinates k C)
    (hFactors : ∀ i, GeometricallyFactorial k (F.factor i))
    (s : Finset J) (t : Finset F.index) :
    HeightOnePurityForFiniteNormalDomains (K ⊗[k] finiteValueCoordinateAlgebra F.factor s t) := by
  let A := finiteValueCoordinateAlgebra F.factor s t
  have hA : GeometricallyFactorial k A :=
    finiteValueCoordinateAlgebra_geometricallyFactorial (k := k) F.factor hFactors s t
  letI : IsDomain A := hA.domain
  letI : Algebra.FiniteType k A := hA.finiteType
  have hBig : HasLaurentBigCell k A := F.finiteCoordinate_hasLaurentBigCell s t
  have hPoints : HasTransitivePointAutomorphisms k A := F.finiteCoordinate_transitivePointAutomorphisms s t
  exact hBig.heightOnePurity_scalarExtension (K := K) hPoints

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 185000 in
/-- Purity at the finite scalar stages passes to their union with the
literal coordinate inclusions. -/
theorem SemisimpleTensorCoordinates.scalarCoordinate_heightOnePurity
    {k K C J : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [CharZero K] [Countable K] [Algebra k K]
    [CommRing C] [Algebra k C]
    [IsDomain (K ⊗[k] (MvPolynomial J k ⊗[k] C))]
    (F : SemisimpleTensorCoordinates k C)
    (hFactors : ∀ i, GeometricallyFactorial k (F.factor i))
    (s : ℕ → Finset J) (t : ℕ → Finset F.index) (hs : Monotone s) (ht : Monotone t)
    (hJ : ∀ u : Finset J, ∃ n, u ⊆ s n) (hI : ∀ u : Finset F.index, ∃ n, u ⊆ t n) :
    HeightOnePurityForFiniteNormalDomains (K ⊗[k] (MvPolynomial J k ⊗[k] C)) := by
  let R := K ⊗[k] (MvPolynomial J k ⊗[k] C)
  let A (n : ℕ) := finiteValueCoordinateAlgebra F.factor (s n) (t n)
  let j (n : ℕ) := scalarCoordinateStageMap (K := K) F.factor (s n) (t n)
  let B (n : ℕ) := (j n).range.toSubring
  let u (n : ℕ) : (K ⊗[k] A n) ≃ₐ[K] (j n).range :=
    AlgEquiv.ofInjective (j n) (scalarCoordinateStageMap_injective F.factor F.tensor (s n) (t n))
  have hB : Monotone B := fun _ _ hab => scalarCoordinateStage_range_mono F.factor (hs hab) (ht hab)
  have hCover (x : R) : ∃ n, x ∈ B n :=
    scalarCoordinateStage_cover F.factor F.tensor s t hs ht hJ hI x
  have hTotal : (⨆ n, B n) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := hCover x
    exact le_iSup B i hi
  have hFF {i j : ℕ} (hij : i ≤ j) :
      letI : Algebra (B i) (B j) := (Subring.inclusion (hB hij)).toAlgebra
      Module.FaithfullyFlat (B i) (B j) :=
    scalarCoordinateStage_transition_faithfullyFlat F.factor F.tensor (hs hij) (ht hij)
  have hLimit (i : ℕ) : Module.Flat (B i) R :=
    (faithfullyFlat_of_subring_exhaustion B hB hTotal i (fun _ hij => hFF hij)).toFlat
  have hCoordinates (i : ℕ) : GeometricallyFactorial k (A i) :=
    finiteValueCoordinateAlgebra_geometricallyFactorial (k := k)
      F.factor hFactors (s i) (t i)
  have hNoeth (i : ℕ) : IsNoetherianRing (B i) := by
    letI : Algebra.FiniteType k (A i) := (hCoordinates i).finiteType
    letI : Algebra.FiniteType K (K ⊗[k] A i) := Algebra.FiniteType.baseChange (R := k) K
    letI : IsNoetherianRing (K ⊗[k] A i) := Algebra.FiniteType.isNoetherianRing K _
    exact isNoetherianRing_of_ringEquiv (K ⊗[k] A i) (u i).toRingEquiv
  have hFactorial (i : ℕ) : UniqueFactorizationMonoid (B i) :=
    scalarCoordinateFactorial_of_equiv (hCoordinates i) (u i).toRingEquiv
  have hPurity (i : ℕ) : HeightOnePurityForFiniteNormalDomains (B i) :=
    (F.finiteCoordinate_scalarExtension_heightOnePurity (K := K) hFactors (s i) (t i)).of_ringEquiv
      (u i).toRingEquiv
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap K R).injective
  apply heightOnePurityForFiniteNormalDomains_of_normalizations R
  intro L _ _ _
  letI : CharZero (FractionRing R) := charZero_of_injective_algebraMap
    (IsFractionRing.injective R (FractionRing R))
  letI : Algebra.IsSeparable (FractionRing R) L := Algebra.IsSeparable.of_integral _ _
  letI : Algebra R L := ((algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))).toAlgebra
  letI : IsScalarTower R (FractionRing R) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro hOne
  refine (normalization_etale_iff_heightOne_of_flat_exhaustion (L := L)
    B hB hCover hNoeth hFactorial hLimit (fun hij => (hFF hij).toFlat) ?_ hPurity).mpr hOne
  intro i j hij N _ _ _ _ _
  letI : Algebra (B i) (B j) := (Subring.inclusion (hB hij)).toAlgebra
  change ∀ [IsDomain (N ⊗[B i] B j)], IsIntegrallyClosed (N ⊗[B i] B j)
  intro _
  exact scalarCoordinateStage_transition_isIntegrallyClosed (K := K) F.factor F.tensor hFactors (hs hij) (ht hij) N

end ScalarCoordinates

private theorem scalarLocalization_heightOnePurity_of_tensorModel
    {k B C E : Type} [Field k] [CommRing B] [IsDomain B] [CommRing C] [CommRing E] [IsDomain E]
    [Algebra k B] [Algebra k C] [Algebra B E]
    (e : (B ⊗[k] C) ≃ₐ[B] E) (hInject : Function.Injective (algebraMap B E))
    (hPure : ∀ [IsDomain (FractionRing B ⊗[k] C)],
      HeightOnePurityForFiniteNormalDomains (FractionRing B ⊗[k] C)) :
    HeightOnePurityForFiniteNormalDomains (Localization (scalarDenominators (algebraMap B E))) := by
  let M := scalarDenominators (algebraMap B E)
  let S := Localization M
  have hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors hInject
  letI : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  let u := scalarLocalizationTensorEquiv e
  letI : IsDomain (FractionRing B ⊗[k] C) := Function.Injective.isDomain u.symm.toRingHom u.symm.injective
  exact hPure.of_ringEquiv u.symm

local notation "k" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance actualScalarStagePurityGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance actualScalarStagePurityCoefficients : Algebra k B₀ := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2900000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- The scalar localization of either actual value ring satisfies purity
for finite normal covers. -/
theorem HasActualValueStageTower.scalarLocalization_heightOnePurity
    {E : Subalgebra k ℂ} {hB : B₀ ≤ E} (h : HasActualValueStageTower E hB) :
    HeightOnePurityForFiniteNormalDomains (Localization (scalarDenominators (Subalgebra.inclusion hB).toRingHom)) := by
  letI : Algebra B₀ E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k B₀ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K := FractionRing B₀
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  letI : Countable B₀ := (Subalgebra.inclusion_injective exponentialAlgebra_le_strictNumerical).countable
  letI : Countable K := countable_fractionRing B₀
  letI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective B₀ K)
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let J := Fin V.initialDimension ⊕ V.furtherVariables
  let C := MvPolynomial J k ⊗[k] V.semisimple
  refine scalarLocalization_heightOnePurity_of_tensorModel («k» := k) (B := B₀) (C := C)
    V.chart (Subalgebra.inclusion_injective hB) ?_
  intro _
  exact V.factors.scalarCoordinate_heightOnePurity (K := K) V.factors.factor_geometricallyFactorial
    T.polynomialSupport T.factors T.polynomialSupport_mono T.factors_mono
    T.polynomialSupport_cover T.factors_cover

end

end EValuesFactorization
