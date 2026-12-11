import EValuesFactorization.ActualValueConjugates
import EValuesFactorization.ActualValueStageTower
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! Equation (7) for the fraction ring of the literal scalar localization. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra
local instance actualScalarRationalCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance actualScalarRationalClosed : IsAlgClosed k :=
  StrictEUnit.stage17_algebraicTaylorField_isAlgClosed

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The fraction ring of the literal scalar localization is a rational
function field over the exponential scalar field. -/
theorem HasActualValueStageTower.exists_scalarLocalizationRationalFunctionEquiv
    {E : Subalgebra k ℂ} {hB : B ≤ E} (h : HasActualValueStageTower E hB) :
    let K := FractionRing B
    let i := (Subalgebra.inclusion hB).toRingHom
    let R := Localization (scalarDenominators i)
    letI : Algebra K R := (scalarFieldMap i).toAlgebra
    letI : Algebra K (FractionRing R) :=
      ((algebraMap R (FractionRing R)).comp (algebraMap K R)).toAlgebra
    ∃ ι : Type, Nonempty (FractionRing (MvPolynomial ι K) ≃ₐ[K] FractionRing R) := by
  let K := FractionRing B
  let F := FractionRing E
  let i := (Subalgebra.inclusion hB).toRingHom
  let hf : Function.Injective i := Subalgebra.inclusion_injective hB
  let M := scalarDenominators i
  let R := Localization M
  letI : Algebra B E := i.toAlgebra
  letI : IsScalarTower k B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K R := (scalarFieldMap i).toAlgebra
  letI : Algebra K (FractionRing R) :=
    ((algebraMap R (FractionRing R)).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R (FractionRing R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K F := (valueFractionScalarMap hf).toAlgebra
  have hM : M ≤ E⁰ := scalarDenominators_le_nonZeroDivisors hf
  letI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors E hM
  letI : Algebra R F := IsLocalization.localizationAlgebraOfSubmonoidLe R F M E⁰ hM
  letI : IsScalarTower E R F := IsLocalization.localization_isScalarTower_of_submonoid_le R F M E⁰ hM
  letI : IsFractionRing R F := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M R F
  letI : IsScalarTower K R F := IsScalarTower.of_algebraMap_eq fun t => by
    have ht : algebraMap K F = (algebraMap R F).comp (algebraMap K R) := by
      apply IsFractionRing.ringHom_ext (A := B)
      intro b
      change valueFractionScalarMap hf (algebraMap B K b) =
        algebraMap R F (scalarFieldMap i (algebraMap B K b))
      rw [valueFractionScalarMap_algebraMap, scalarFieldMap_algebraMap, ← IsScalarTower.algebraMap_apply E R F]
    exact RingHom.congr_fun ht t
  obtain ⟨_, _, V, _⟩ := h
  obtain ⟨ι, x, hx, hTop, _⟩ := V.exists_pureLaurentFractionCoordinates hf
  let a := hx.aevalEquivField.trans
    ((IntermediateField.equivOfEq hTop).trans IntermediateField.topEquiv)
  let b : FractionRing R ≃ₐ[K] F := (FractionRing.algEquiv (A := R) F).restrictScalars K
  exact ⟨ι, ⟨a.trans b.symm⟩⟩

end

end EValuesFactorization
