import EValuesFactorization.ActualScalarEtaleMorphisms
import EValuesFactorization.EtaleScalarCoordinateTower
import EValuesFactorization.LocalizedUnits

/-! Essential surjectivity of scalar extension on the actual localizations. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualScalarClassificationCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance actualScalarClassificationGroundClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 175000 in
/-- Every finite étale algebra over the literal scalar localization comes
from the fraction field of the original exponential coefficient ring. -/
theorem HasActualValueStageTower.scalarModels_essentiallySurjective
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let R := Localization (scalarDenominators i)
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    HasScalarEtaleModels K R := by
  letI : Algebra B E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  let R := Localization (scalarDenominators i)
  letI : Algebra K R := (scalarFieldMap i).toAlgebra
  let Ω := AlgebraicClosure K
  letI : Countable strictNumericalValueAlgebra := strictValueSubring_countable
  letI : Countable B := (Subalgebra.inclusion_injective exponentialAlgebra_le_strictNumerical).countable
  letI : Countable K := countable_fractionRing B
  obtain ⟨_, _, V, ⟨T⟩⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let J := Fin V.initialDimension ⊕ V.furtherVariables
  let P := MvPolynomial J k
  let C := P ⊗[k] V.semisimple
  let ε : C →ₐ[k] k := (Algebra.TensorProduct.lid k k).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval (fun _ : J => (0 : k))) V.semisimpleAugmentation)
  have hC := constantUnits_of_tensorModel V.chart ε hUnits
  have hΩ := constantUnits_tensor_of_constantUnits (A := Ω) ε hC
  have hModel := V.factors.scalarCoordinate_hasScalarEtaleModels (K := K)
    V.factors.factor_geometricallyFactorial T.polynomialSupport T.factors T.polynomialSupport_mono T.factors_mono
    T.polynomialSupport_cover T.factors_cover ε hΩ
  exact hModel.of_algEquiv (scalarLocalizationTensorAlgEquiv V.chart)

/-- Every finite étale algebra over the strict scalar localization is a scalar model. -/
theorem strict_scalarModels_essentiallySurjective :
    let K := FractionRing B
    let R := Localization (scalarDenominators exponentialToStrict)
    letI : Algebra K R := (scalarFieldMap exponentialToStrict).toAlgebra
    HasScalarEtaleModels K R :=
  strict_valueStageTower.scalarModels_essentiallySurjective
    (fun u => strict_unit_mem_scalarImage
      (u : strictNumericalValueAlgebra) u.isUnit)

/-- Every finite étale algebra over the broad scalar localization is a scalar model. -/
theorem wide_scalarModels_essentiallySurjective :
    let K := FractionRing B
    let R := Localization (scalarDenominators exponentialToWide)
    letI : Algebra K R := (scalarFieldMap exponentialToWide).toAlgebra
    HasScalarEtaleModels K R :=
  wide_valueStageTower.scalarModels_essentiallySurjective
    (fun u => wide_unit_mem_scalarImage
      (u : wideNumericalValueAlgebra) u.isUnit)

end

end EValuesFactorization
