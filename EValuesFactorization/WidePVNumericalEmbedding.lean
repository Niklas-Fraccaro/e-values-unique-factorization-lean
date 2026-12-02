import EValuesFactorization.WidePVNumericalChart
import EValuesFactorization.Units

/-! Literal complex embeddings from marked ordinary charts. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing
attribute [local instance 3000] originalPVConstantsAlgebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι A₀}
  (P : RamifiedFundamental F Y)

local notation "D₀" => wideFrobeniusAlgebra F
local notation "V₀" => wideStageValues D₀

/-- The chart's inverse realizes group coordinates in the actual complex value ring. -/
def widePVActualNumericalEmbedding (p : V₀ →ₐ[k₀] k₀) : widePVGroup P →ₐ[k₀] ℂ :=
  (V₀).val.comp (widePVActualNumericalChart P p).symm.toAlgHom

theorem widePVActualNumericalEmbedding_injective (p : V₀ →ₐ[k₀] k₀) :
    Function.Injective (widePVActualNumericalEmbedding P p) :=
  Subtype.val_injective.comp (widePVActualNumericalChart P p).symm.injective

theorem widePVActualNumericalEmbedding_chart (p : V₀ →ₐ[k₀] k₀) (v : V₀) :
    widePVActualNumericalEmbedding P p (widePVActualNumericalChart P p v) = (v : ℂ) :=
  congrArg Subtype.val ((widePVActualNumericalChart P p).symm_apply_apply v)

theorem widePVActualNumericalEmbedding_unit (p : V₀ →ₐ[k₀] k₀) (u : (widePVGroup P)ˣ) :
    IsAlgebraicScalarExp (widePVActualNumericalEmbedding P p (u : widePVGroup P)) := by
  let g : widePVGroup P →+* WideE.valueSubring :=
    (Subring.inclusion (wideStageValues_le D₀)).comp (widePVActualNumericalChart P p).symm.toRingHom
  exact (WideE.isUnit_valueSubring_iff_algebraicScalarExp (g (u : widePVGroup P))).mp (u.isUnit.map g)

end

end EValuesFactorization
