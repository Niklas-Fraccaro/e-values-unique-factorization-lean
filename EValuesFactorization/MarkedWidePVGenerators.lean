import EValuesFactorization.WidePVGroup
import EValuesFactorization.DeterminantInverseFrame

/-! Literal matrix generators of the marked arithmetic PV candidate. -/

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Matrix

namespace EValuesFactorization

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "L" => RatFunc (LaurentSeries κ)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {n : ℕ} {F : BroadArithmeticFrame (Fin n)}
  {Y : Matrix (Fin n) (Fin n) (subfieldEntireFunctionAlgebra κ)}
  (W : RamifiedFundamental F Y)

local instance markedLowerCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance markedLowerCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The marked fundamental matrix, with one determinant-inverse row, is a
horizontal generator by its entries of the original PV candidate. -/
theorem exists_markedWidePVGeneratingFrame :
    ∃ U : (Matrix (Fin (n + 1)) (Fin (n + 1)) W.candidate)ˣ,
      Algebra.adjoin Q (Set.range fun ij : Fin (n + 1) × Fin (n + 1) => U.val ij.1 ij.2) = ⊤ ∧
      matrixDerivative (widePVCandidateDerivation W) U.val =
        ((algebraMap Q W.candidate).comp (stage17_laurentBasePullback κ W.degree)).mapMatrix
          (determinantInverseFinConnection F.system) * U.val := by
  let Z := stage17_formalFundamental κ W.degree W.positive F.amplitudes W.factor
  let A := (stage17_laurentBasePullback κ W.degree).mapMatrix F.system
  let δ := manuscriptBaseDerivation (k := κ) W.degree
  let D := formalAmbientDerivation (k := κ) W.degree W.positive
  have hDet : Z.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Z).mp W.invertible)
  let V : (Matrix (Fin n) (Fin n) W.candidate)ˣ := candidateMatrixUnit (B := Q) Z hDet
  have hBase (a : Q) : D (algebraMap Q L a) = algebraMap Q L (δ a) :=
    formalBaseEmbedding_differential W.degree W.positive a
  have hEntry (i j : Fin n) : D (Z i j) = ∑ l, algebraMap Q L (A i l) * Z l j := by
    have h := congrFun (congrFun W.equation i) j
    simpa only [matrixDerivative_apply, Matrix.mul_apply, Matrix.map_apply] using h
  let e := (algebraMap Q W.candidate).comp (stage17_laurentBasePullback κ W.degree)
  have hV : matrixDerivative (widePVCandidateDerivation W) V.val = e.mapMatrix F.system * V.val :=
    candidateKDerivation_ode δ D Z A hDet hBase hEntry
  have hGen : Algebra.adjoin Q (insert V.inv.det (Set.range fun ij : Fin n × Fin n => V.val ij.1 ij.2)) = ⊤ :=
    candidateMatrixUnit_generates (B := Q) Z hDet
  refine ⟨determinantInverseFinFrame V, determinantInverseFinFrame_generates V hGen, ?_⟩
  have hEquation := determinantInverseFinFrame_equation (widePVCandidateDerivation W) (e.mapMatrix F.system) V hV
  have hMapped : e.mapMatrix (determinantInverseFinConnection F.system) =
      determinantInverseFinConnection (e.mapMatrix F.system) :=
    determinantInverseFinConnection_map e F.system
  change _ = e.mapMatrix (determinantInverseFinConnection F.system) * _
  rw [hMapped]
  exact hEquation

end EValuesFactorization
