import EValuesFactorization.WidePVGroup
import EValuesFactorization.PVOrdinaryFiberTransition

/-! The ordinary fiber chart of an actual PV group with its algebraic point specified. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped TensorProduct

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q₀" => LaurentLogBase k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι (subfieldEntireFunctionAlgebra k₀)}
  (P : RamifiedFundamental F Y)

local instance (priority := 3000) widePVMarkedRing : CommRing P.candidate := P.candidate.toCommRing
local instance (priority := 3000) widePVMarkedBaseAlgebra : Algebra Q₀ P.candidate := P.candidate.algebra
local instance (priority := 3000) widePVMarkedBaseModule : Module Q₀ P.candidate :=
  (widePVMarkedBaseAlgebra P).toModule

local notation "p₀" => laurentLogBasePoint k₀

private theorem widePVFiberIdeal_eq_marked : widePVFiberIdeal P = markedFiberIdeal p₀ P.candidate := by
  rw [widePVFiberIdeal, markedFiberIdeal, laurentLogBasePoint_kernel]
  rfl

/-- There is an algebraic point of the actual PV algebra over the ordinary base point. -/
theorem exists_widePVPointOverOrdinary :
    ∃ p : P.candidate →ₐ[k₀] k₀, p.comp (IsScalarTower.toAlgHom k₀ Q₀ P.candidate) = p₀ := by
  letI : Algebra Q₀ k₀ := (p₀).toRingHom.toAlgebra
  letI : IsScalarTower k₀ Q₀ k₀ := IsScalarTower.of_algHom p₀
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  letI : Module.FaithfullyFlat Q₀ P.candidate := widePVCandidate_faithfullyFlat P
  letI : Algebra.FiniteType Q₀ P.candidate := (widePVTorsor P).finiteType
  obtain ⟨u⟩ := algebraicFiber_has_point (k := k₀) (B := Q₀) (R := P.candidate)
  let p := WideE.componentSections Q₀ k₀ P.candidate u
  refine ⟨p.restrictScalars k₀, ?_⟩
  apply AlgHom.ext
  intro a
  change p (algebraMap Q₀ P.candidate a) = (p₀) a
  exact p.commutes a

/-- A chosen algebraic point gives a specified chart from the actual ordinary fiber
to the relative group coordinates. -/
def widePVMarkedChart (p : P.candidate →ₐ[k₀] k₀)
    (hp : p.comp (IsScalarTower.toAlgHom k₀ Q₀ P.candidate) = p₀) :
    (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[k₀] widePVGroup P := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  exact (Ideal.quotientEquivAlgOfEq k₀ (widePVFiberIdeal_eq_marked P)).trans
    ((markedFiberQuotientEquiv p₀ P.candidate).trans (markedTorsorChartOfLift p₀ (widePVTorsor P) p hp))

theorem widePVMarkedChart_mk (p : P.candidate →ₐ[k₀] k₀)
    (hp : p.comp (IsScalarTower.toAlgHom k₀ Q₀ P.candidate) = p₀) (x : P.candidate) :
    letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
    widePVMarkedChart P p hp (Ideal.Quotient.mk _ x) =
      pointTensorEval p (widePVGroup P) ((widePVTorsor P).coaction x) := by
  letI : HopfAlgebra k₀ (widePVGroup P) := widePVGroupHopf P
  simp only [widePVMarkedChart, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    markedFiberQuotientEquiv_mk]
  exact markedTorsorChartOfLift_includeRight p₀ (widePVTorsor P) p hp x

end

end EValuesFactorization
