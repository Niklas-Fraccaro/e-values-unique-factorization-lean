import EValuesFactorization.ActualValueNormalizationStages
import EValuesFactorization.NormalLocalizedBaseChange
import EValuesFactorization.NormalSplitStageBaseChange

/-! Normality of base changes along the actual localized value-stage inclusions. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

local notation "k₀" => WideE.AlgebraicComplex

local instance localizedStageNormalField : Field k₀ := inferInstance
local instance localizedStageNormalClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance localizedStageNormalScalars : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- For the embedded value-stage tower, an inclusion between principal-localization models
preserves normality in every base change that is a domain and is injective over the lower ring. -/
theorem FiniteValueStageTower.isIntegrallyClosed_localizedStage_baseChange
    {E C I J : Type} [CommRing E] [IsDomain E] [Algebra k₀ E] [CommRing C] [Algebra k₀ C]
    {e : ValueStageChart k₀ exponentialAlgebra E C J} {F : I → Subalgebra k₀ C}
    (T : FiniteValueStageTower e F) (hF : ∀ i, GeometricallyFactorial k₀ (F i))
    {S : Type} [CommRing S] [Algebra E S] {M : Submonoid E} [IsLocalization M S]
    (hM : M ≤ E⁰) (W : LocalizedStageExhaustion (T.splitExhaustion hF).stage M S)
    {i j : ℕ} (hij : i ≤ j)
    {N : Type} [CommRing N] [IsDomain N] [IsIntegrallyClosed N] [Algebra (W.stage i) N]
    (hN : Function.Injective (algebraMap (W.stage i) N)) :
    letI : Algebra (W.stage i) (W.stage j) := (Subring.inclusion (W.stage_mono hij)).toAlgebra
    ∀ [IsDomain (N ⊗[W.stage i] W.stage j)], IsIntegrallyClosed (N ⊗[W.stage i] W.stage j) := by
  let U := T.splitExhaustion hF
  let m := W.index i
  let n := W.index j
  let hmn := W.index_mono hij
  let A := U.stage m
  let B := U.stage n
  let L := W.stage i
  let P := W.stage j
  letI : Algebra L P := (Subring.inclusion (W.stage_mono hij)).toAlgebra
  intro _
  letI : Algebra A B := (Subring.inclusion (U.monotone hmn)).toAlgebra
  letI : Algebra A L := W.numeratorAlgebra i
  letI : Algebra B P := W.numeratorAlgebra j
  letI : Algebra A P := ((algebraMap B P).comp (algebraMap A B)).toAlgebra
  let aN : Algebra A N := ((algebraMap L N).comp (algebraMap A L)).toAlgebra
  letI := aN
  letI : IsScalarTower A B P := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A L P := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  letI : IsScalarTower A L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Flat A B := (U.transition_faithfullyFlat m n hmn).toFlat
  letI := W.isLocalizationAway i
  letI := W.isLocalizationAway j
  have hA : Function.Injective (algebraMap A L) := fun _ _ h =>
    Subtype.ext (IsLocalization.injective S hM (congrArg (fun z : L => (z : S)) h))
  have hB : Function.Injective (algebraMap B P) := fun _ _ h =>
    Subtype.ext (IsLocalization.injective S hM (congrArg (fun z : P => (z : S)) h))
  obtain ⟨c, _, hc, _⟩ := T.exists_splitChart hF hmn (U.monotone hmn)
  exact isIntegrallyClosed_baseChange_of_localizations (Submonoid.powers (W.denominatorProduct i))
    (Submonoid.powers (W.denominatorProduct j)) (hN.comp hA) hB
    (@SplitValueStageChart.isIntegrallyClosed_baseChange E N _ (U.stage m) (U.stage n)
      (U.monotone hmn) c hc _ _ _ aN)

end

end EValuesFactorization
