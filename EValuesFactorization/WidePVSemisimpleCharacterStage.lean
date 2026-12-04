import EValuesFactorization.MarkedSemisimpleStageData
import EValuesFactorization.UniversalCharacterStageData
import EValuesFactorization.WidePVUniversalAdjointCover

/-! Package the actual arithmetic witnesses for the compatible
semisimple character-fiber construction. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule
attribute [local instance 3000] originalPVConstantsAlgebra

local instance widePVSemisimpleStageGroundClosed : IsAlgClosed k₀ :=
  stage17_algebraicTaylorField_isAlgClosed
local instance widePVSemisimpleStageExponentialAlgebra : Algebra k₀ exponentialAlgebra :=
  exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVSemisimpleStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) :=
  widePVGroupHopf (P n)
local instance widePVSemisimpleStageDomain (n : ℕ) : IsDomain (Hₙ n) :=
  widePVGroup_isDomain (P n)
local instance widePVSemisimpleStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

variable (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
  (cl : ∀ n (u : (Hₙ n)ˣ), IsAlgebraicScalarExp (ev n (u : Hₙ n)))

local notation "b" => (fun n => numericalCharacterGroupBialgHom (ev n) (cl n) (hev n))

set_option maxHeartbeats 2800000 in
/-- The record retains the same numerical character and semisimple
fiber together with the literal arithmetic comparison. -/
theorem nonempty_widePVSemisimpleCharacterStage {hV : Monotone Vₙ} {n : ℕ}
    (h : HasFactorialAdjointCoverRealization F P hV n)
    (hDomain : IsDomain (Hₙ n ⧸ hopfKernelIdeal (b n))) :
    Nonempty (MarkedSemisimpleStageData b
      (fun a z hle t => IsWidePVNumericalTransition (P a) (P z) (hV hle) t) n) := by
  letI : IsDomain (Hₙ n ⧸ hopfKernelIdeal (b n)) := hDomain
  obtain ⟨Q, hQ, hDetect, D, ringD, hopfD, domD, ftD, hUnits, i, hi, hKer, hLiteral, hCover⟩ :=
    HasFactorialAdjointCoverRealization.exists_universalCover F P h
  letI : CommRing D := ringD
  letI : HopfAlgebra k₀ D := hopfD
  letI : IsDomain D := domD
  letI : Algebra.FiniteType k₀ D := ftD
  letI : HopfAlgebra k₀ Q.base := Q.isHopf.hopfAlgebra
  let marked (m : ℕ) (hm : n ≤ m) (t : Hₙ n →ₐc[k₀] Hₙ m) : Prop :=
    IsWidePVNumericalTransition (P n) (P m) (hV hm) t
  have hPacket := universalCharacterStage_of_markedAdjointCover (L := FractionRing exponentialAlgebra)
    (fun n => ↥(Hₙ n)) (b n) (numericalCharacterGroupBialgHom_contains_characters (ev n) (hev n) (cl n))
    marked Q hQ hDetect hUnits i hi hKer hLiteral hCover
  obtain ⟨Q, hQ, _, D, ringD, hopfD, domD, ftD, _, i, hi, _, hLiteral, hKilling,
    c, hc, hDomS, hFtS, hInjA, hFiniteA, g, hg, hSquare, _, hU,
    B, ringB, hopfB, domB, ftB, _, _, j, hUniversal, m, hm, t, v, hRealizes, hMarked⟩ := hPacket
  exact ⟨{
    reductive := Q
    reductiveData := hQ
    character := c
    characterSquare := hc
    adjoint := D
    adjointRing := ringD
    adjointHopf := hopfD
    adjointDomain := domD
    adjointFiniteType := ftD
    adjointKilling := hKilling
    adjointInclusion := i
    adjointInjective := hi
    literalAdjoint := hLiteral
    semisimpleDomain := hDomS
    semisimpleFiniteType := hFtS
    adjointFiberInjective := hInjA
    adjointFiberFinite := hFiniteA
    projection := g
    projectionInjective := hg
    projectionSquare := hSquare
    unitriangular := hU
    cover := B
    coverRing := ringB
    coverHopf := hopfB
    coverDomain := domB
    coverFiniteType := ftB
    covering := j
    universal := hUniversal
    later := m
    later_le := hm
    transition := t
    realization := v
    realizationSquare := hRealizes
    marked := hMarked }⟩

end

end EValuesFactorization
