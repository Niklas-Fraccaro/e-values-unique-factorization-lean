import EValuesFactorization.WidePVValueFiber
import EValuesFactorization.PVConstantsTorsor
import WideEIntegralClosed.PicardVessiotFiber
import WideE.HopfSmoothLocus

/-! Coordinates of the relative differential Galois group on the actual
ordinary fiber of a broad Frobenius frame. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped Matrix BigOperators TensorProduct

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q₀" => LaurentLogBase k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra
attribute [local instance] StrictEUnit.formalAmbientBaseTower
attribute [local instance] StrictEUnit.laurentLogPointAlgebra
attribute [local instance] StrictEUnit.laurentLogPointTower

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra k₀)}
  (P : RamifiedFundamental F Y)

local instance (priority := 3000) widePVGroupCandidateRing : CommRing P.candidate := P.candidate.toCommRing
local instance (priority := 3000) widePVGroupCandidateAlgebra : Algebra Q₀ P.candidate := P.candidate.algebra
local instance (priority := 3000) widePVGroupCandidateModule : Module Q₀ P.candidate :=
  (widePVGroupCandidateAlgebra P).toModule

local instance (priority := 3500) widePVGroupTensorRing : CommRing (P.candidate ⊗[Q₀] P.candidate) :=
  Algebra.TensorProduct.instCommRing (R := Q₀) (A := P.candidate) (B := P.candidate)

local instance (priority := 4000) widePVGroupTensorNonAssocSemiring :
    NonAssocSemiring (P.candidate ⊗[Q₀] P.candidate) :=
  (widePVGroupTensorRing P).toNonAssocSemiring

local notation "δ" => manuscriptBaseDerivation (k := k₀) P.degree
local notation "D" => formalAmbientDerivation (k := k₀) P.degree P.positive
local notation "M" => F.system.map (stage17_laurentBasePullback k₀ P.degree)
local notation "U" => stage17_formalFundamental k₀ P.degree P.positive F.amplitudes P.factor

private theorem widePV_base_differential (p : Q₀) :
    D (algebraMap Q₀ L₀ p) = algebraMap Q₀ L₀ (δ p) :=
  formalBaseEmbedding_differential P.degree P.positive p

private theorem widePV_matrix_solution (i j : ι) :
    D (U i j) = ∑ l, (algebraMap Q₀ L₀ (M i l)) * U l j := by
  have h := congrFun (congrFun P.equation i) j
  simpa only [matrixDerivative_apply, Matrix.mul_apply, Matrix.map_apply] using h

private theorem widePV_matrix_det_ne_zero : Matrix.det U ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det U).mp P.invertible)

private theorem widePV_base_simple :
    ∀ I : Ideal Q₀, (∀ x ∈ I, δ x ∈ I) → I ≠ ⊥ → I = ⊤ :=
  manuscriptBase_stable_ideal_eq_top (k := k₀) P.degree P.positive

private theorem widePV_constants (a : L₀) (h : D a = 0) :
    ∃ c : k₀, algebraMap k₀ L₀ c = a :=
  (formalAmbientDerivation_constants P.degree P.positive a).mp h

private def widePVBaseResidue : (Q₀ ⧸ laurentLogBasePointIdeal k₀) ≃ₐ[Q₀] k₀ where
  toRingEquiv := (laurentLogBasePointQuotientEquiv k₀).toRingEquiv
  commutes' p := laurentLogBasePointQuotientEquiv_mk k₀ p

/-- The coordinate algebra of the relative PV group for the given broad frame. -/
abbrev widePVGroup :=
  matrixPVGroup δ D M U (widePV_base_differential P) (widePV_matrix_solution P)

local instance (priority := 4000) widePVGroupCoordinateRing : CommRing (widePVGroup P) :=
  (widePVGroup P).toCommRing

/-- The relative PV group structure on the actual coordinate algebra. -/
def widePVGroupHopf : HopfAlgebra k₀ (widePVGroup P) := by
  letI : IsNoetherianRing Q₀ := laurentLogBase_isNoetherianRing k₀
  exact matrixPVHopf δ D M U (widePV_base_differential P) (widePV_matrix_solution P)
    (widePV_matrix_det_ne_zero P) (widePV_base_simple P) (widePV_constants P)

/-- At the marked ordinary base point the PV fiber is the group torsor
trivialized by an algebraic point. -/
def widePVFiberChart : (P.candidate ⧸ widePVFiberIdeal P) ≃ₐ[k₀] widePVGroup P := by
  letI : IsNoetherianRing Q₀ := laurentLogBase_isNoetherianRing k₀
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  exact matrixPVFiberEquiv δ D M U (widePV_base_differential P) (widePV_matrix_solution P)
    (widePV_matrix_det_ne_zero P) (widePV_base_simple P) (widePV_constants P)
    (laurentLogBasePointIdeal k₀) widePVBaseResidue

theorem widePVGroup_finiteType : Algebra.FiniteType k₀ (widePVGroup P) := by
  letI : IsNoetherianRing Q₀ := laurentLogBase_isNoetherianRing k₀
  letI : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed
  exact matrixPVGroup_finiteType δ D M U (widePV_base_differential P) (widePV_matrix_solution P)
    (widePV_matrix_det_ne_zero P) (widePV_base_simple P) (widePV_constants P)
    (laurentLogBasePointIdeal k₀) widePVBaseResidue

/-- Numerical realization of the fiber proves integrality of the coordinate
algebra of the relative PV group. -/
theorem widePVGroup_isDomain : IsDomain (widePVGroup P) := by
  let e : (P.candidate ⧸ widePVFiberIdeal P) ≃+* widePVGroup P := (widePVFiberChart P).toRingEquiv
  let j : widePVGroup P →+* WideE.valueSubring := (widePVFiberEmbedding P).comp e.symm.toRingHom
  exact Function.Injective.isDomain j ((widePVFiberEmbedding_injective P).comp e.symm.injective)

/-- The relative group is connected because its numerical fiber algebra is a domain. -/
theorem widePVGroup_connected : ConnectedSpace (PrimeSpectrum (widePVGroup P)) := by
  letI : IsDomain (widePVGroup P) := widePVGroup_isDomain P
  exact @IrreducibleSpace.connectedSpace _ _ (PrimeSpectrum.irreducibleSpace (R := widePVGroup P))

private theorem hopf_smooth_of_domain {k H : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] (h : IsDomain H) : Algebra.Smooth k H := by
  letI := h
  exact WideE.hopfSmooth_of_isReduced

/-- The relative group is smooth over the algebraic coefficient field. -/
theorem widePVGroup_smooth : Algebra.Smooth k₀ (widePVGroup P) :=
  @hopf_smooth_of_domain k₀ (widePVGroup P) inferInstance inferInstance
    stage17_algebraicTaylorField_isAlgClosed (widePVGroupCoordinateRing P) (widePVGroupHopf P)
    (widePVGroup_finiteType P) (widePVGroup_isDomain P)

/-- The Euler derivation on the actual matrix PV algebra. -/
def widePVCandidateDerivation : Derivation k₀ P.candidate P.candidate :=
  candidateKDerivation δ D U M (widePV_base_differential P) (widePV_matrix_solution P)

theorem widePVCandidateDerivation_algebraMap (b : Q₀) :
    widePVCandidateDerivation P (algebraMap Q₀ P.candidate b) =
      algebraMap Q₀ P.candidate (δ b) :=
  candidateKDerivation_base δ D U M (widePV_base_differential P) (widePV_matrix_solution P) b

theorem widePVCandidateDerivation_coe (a : P.candidate) :
    (widePVCandidateDerivation P a).val = D a.val := rfl

theorem widePVCandidate_exact_constants (a : P.candidate) (h : widePVCandidateDerivation P a = 0) :
    ∃ c : k₀, algebraMap k₀ P.candidate c = a := by
  obtain ⟨c, hc⟩ := widePV_constants P a.val (congrArg Subtype.val h)
  exact ⟨c, Subtype.ext hc⟩

theorem widePVCandidate_faithfullyFlat : Module.FaithfullyFlat Q₀ P.candidate := by
  letI : IsNoetherianRing Q₀ := laurentLogBase_isNoetherianRing k₀
  exact matrixGeneratedAlgebra_faithfullyFlat δ D U M (widePV_matrix_det_ne_zero P)
    (widePV_base_differential P) (widePV_matrix_solution P) (widePV_base_simple P)

theorem widePVCandidateConstantMultiplication_bijective :
    Function.Bijective (pvConstantMultiplication δ (widePVCandidateDerivation P)
      (widePVCandidateDerivation_algebraMap P)) := by
  let flat : Module.Flat Q₀ (matrixGeneratedAlgebra (B := Q₀) U) :=
    (widePVCandidate_faithfullyFlat P).toFlat
  exact @candidateConstantMultiplication_bijective k₀ Q₀ L₀ ι
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance δ D U M (widePV_matrix_det_ne_zero P) flat
    (widePV_base_differential P) (widePV_matrix_solution P) (widePV_constants P)

/-- The PV action on the actual matrix algebra is the action by its relative constants. -/
def widePVTorsor :
    letI := widePVGroupHopf P
    WideE.AffineHopfTorsor k₀ Q₀ P.candidate (widePVGroup P) :=
  pvConstantsTorsor δ (widePVCandidateDerivation P) (widePVCandidateDerivation_algebraMap P)
    (widePVCandidateConstantMultiplication_bijective P) (widePVCandidate_exact_constants P)
    (widePVCandidate_faithfullyFlat P) (widePVGroup_finiteType P)

theorem widePVTorsor_differential (a : P.candidate) :
    letI := widePVGroupHopf P
    StrictEUnit.tensorDerivation (widePVCandidateDerivation P) ((widePVTorsor P).coaction a) =
      (widePVTorsor P).coaction (widePVCandidateDerivation P a) :=
  pvConstantsTorsor_coaction_differential δ (widePVCandidateDerivation P) (widePVCandidateDerivation_algebraMap P)
    (widePVCandidateConstantMultiplication_bijective P) (widePVCandidate_exact_constants P)
    (widePVCandidate_faithfullyFlat P) (widePVGroup_finiteType P) a

end

end EValuesFactorization
