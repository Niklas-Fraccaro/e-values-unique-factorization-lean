import EValuesFactorization.ActualScalarEtaleClassification
import EValuesFactorization.FiniteEtaleCategory

/-! The finite étale category equivalence of Proposition 15 on the actual localizations. -/

namespace EValuesFactorization

noncomputable section

open CategoryTheory

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualScalarEquivalenceCoefficients : Algebra k B := exponentialAlgebra.algebra

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The actual scalar extension functor is an equivalence on finite étale algebras. -/
theorem HasActualValueStageTower.scalarExtension_isEquivalence
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, ∃ b : B, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let R := Localization (scalarDenominators i)
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    (FiniteEtaleCat.baseChange K R).IsEquivalence := by
  let K := FractionRing B
  let i := (Subalgebra.inclusion hB).toRingHom
  let R := Localization (scalarDenominators i)
  letI : Algebra K R := (scalarFieldMap i).toAlgebra
  exact FiniteEtaleCat.baseChange_isEquivalence (h.scalarModels_essentiallySurjective hUnits)
    (fun X Y => h.scalarModels_fullyFaithful X.carrier Y.carrier)

set_option synthInstance.maxHeartbeats 150000 in
/-- Scalar extension gives the equivalence over the strict scalar localization. -/
theorem strict_scalarExtension_isEquivalence :
    let K := FractionRing B
    let R := Localization (scalarDenominators exponentialToStrict)
    letI : Algebra K R := (scalarFieldMap exponentialToStrict).toAlgebra
    (FiniteEtaleCat.baseChange K R).IsEquivalence :=
  strict_valueStageTower.scalarExtension_isEquivalence
    (fun u => strict_unit_mem_scalarImage (u : strictNumericalValueAlgebra) u.isUnit)

set_option synthInstance.maxHeartbeats 150000 in
/-- Scalar extension gives the equivalence over the broad scalar localization. -/
theorem wide_scalarExtension_isEquivalence :
    let K := FractionRing B
    let R := Localization (scalarDenominators exponentialToWide)
    letI : Algebra K R := (scalarFieldMap exponentialToWide).toAlgebra
    (FiniteEtaleCat.baseChange K R).IsEquivalence :=
  wide_valueStageTower.scalarExtension_isEquivalence
    (fun u => wide_unit_mem_scalarImage (u : wideNumericalValueAlgebra) u.isUnit)

end

end EValuesFactorization
