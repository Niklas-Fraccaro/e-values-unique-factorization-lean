import EValuesFactorization.WidePVMarkedChart
import EValuesFactorization.WidePVValueAlgebra

/-! Algebraic points of numerical value stages lift to the corresponding ordinary PV points. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀
local notation "Q₀" => LaurentLogBase kL

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorAlgebra wideCommonPrefactorModule
attribute [local instance 3500] wideCommonTensorRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι (subfieldEntireFunctionAlgebra kL)}
  (P : RamifiedFundamental F Y)

local notation "S₀" => wideFrobeniusAlgebra F
local notation "V₀" => wideStageValues S₀
local notation "p₀" => laurentLogBasePoint kL

local instance widePVPointCandidateRing : CommRing P.candidate := P.candidate.toCommRing
local instance widePVPointValuesScalars : Algebra kL V₀ := (V₀).algebra

/-- A point of the numerical value stage lifted along ordinary evaluation. -/
def widePVPointOfValueAlgebra (p : V₀ →ₐ[kL] kL) : P.candidate →ₐ[kL] kL :=
  p.comp ((widePVFiberValueAlgEquiv P).toAlgHom.comp (Ideal.Quotient.mkₐ kL (widePVFiberIdeal P)))

theorem widePVPointOfValueAlgebra_overOrdinary (p : V₀ →ₐ[kL] kL) :
    (widePVPointOfValueAlgebra P p).comp (IsScalarTower.toAlgHom kL Q₀ P.candidate) = p₀ := by
  let e := widePVPointOfValueAlgebra P p
  apply AlgHom.ext
  intro q
  let v := (p₀) q
  have hI : q - algebraMap kL Q₀ v ∈ laurentLogBasePointIdeal kL := by
    rw [← laurentLogBasePoint_kernel]
    change (p₀) (q - algebraMap kL Q₀ v) = 0
    rw [map_sub, (p₀).commutes]
    exact sub_self v
  have hJ : algebraMap Q₀ P.candidate (q - algebraMap kL Q₀ v) ∈ widePVFiberIdeal P :=
    Ideal.mem_map_of_mem (algebraMap Q₀ P.candidate) hI
  have hzero : e (algebraMap Q₀ P.candidate (q - algebraMap kL Q₀ v)) = 0 := by
    change p ((widePVFiberValueAlgEquiv P) (Ideal.Quotient.mk _ _)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hJ, map_zero, map_zero]
  have h : e (algebraMap Q₀ P.candidate q) - v = 0 := by
    calc
      e (algebraMap Q₀ P.candidate q) - v =
          e (algebraMap Q₀ P.candidate q) - e (algebraMap Q₀ P.candidate (algebraMap kL Q₀ v)) := by
        rw [← IsScalarTower.algebraMap_apply kL Q₀ P.candidate v, e.commutes]
        rfl
      _ = e (algebraMap Q₀ P.candidate (q - algebraMap kL Q₀ v)) := by rw [map_sub, map_sub]
      _ = 0 := hzero
  change e (algebraMap Q₀ P.candidate q) = v
  exact sub_eq_zero.mp h

theorem widePVPointOfValueAlgebra_prefactor (p : V₀ →ₐ[kL] kL) (x : S₀) :
    widePVPointOfValueAlgebra P p
        (wideRamifiedStageEquiv P (x ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree))) =
      p ⟨wideStageEvaluation S₀ x, ⟨x.val, x.property, rfl⟩⟩ := by
  change p ((widePVFiberValueAlgEquiv P) (Ideal.Quotient.mk _ _)) = _
  apply congrArg p
  apply Subtype.ext
  change (widePVFiberEmbedding P (Ideal.Quotient.mk _ (wideRamifiedStageEquiv P
    (x ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)))) : ℂ) = (wideStageEvaluation S₀ x : ℂ)
  rw [widePVFiberEmbedding_prefactor]

end

end EValuesFactorization
