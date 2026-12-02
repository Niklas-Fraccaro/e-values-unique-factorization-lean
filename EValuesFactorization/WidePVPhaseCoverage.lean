import EValuesFactorization.WidePVMarkedChart
import EValuesFactorization.WidePVValueAlgebra
import EValuesFactorization.FirstOrderExponentialValues

/-! Every exponential unit of an actual stage realizes its phase in the PV group. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀
local notation "Q₀" => LaurentLogBase kL
local notation "L₀" => RatFunc (LaurentSeries kL)

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorAlgebra wideCommonPrefactorModule
attribute [local instance 3500] wideCommonTensorRing
attribute [local instance 4000] wideCommonTensorNonAssocSemiring

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : BroadArithmeticFrame ι} {Y : Matrix ι ι (subfieldEntireFunctionAlgebra kL)}
  (P : RamifiedFundamental F Y)

local notation "S₀" => wideFrobeniusAlgebra F
local notation "T₀" => RamifiedRelativeStage k₀ P.degree S₀
local notation "H₀" => widePVGroup P

local instance (priority := 3000) widePVPhaseCandidateRing : CommRing P.candidate := P.candidate.toCommRing
local instance (priority := 3000) widePVPhaseGroupRing : CommRing H₀ := widePVGroupCoordinateRing P
local instance (priority := 3000) widePVPhaseGroupAlgebra : Algebra kL H₀ := (widePVGroup P).algebra

/-- If both phases of an exponential unit are in the prefactor stage, the actual
relative PV group supplies a normalized grouplike with that numerical phase. -/
theorem exists_widePVNormalizedGrouplike_with_phase (b : k₀)
    (hb : wideLaurentExponential b ∈ S₀) (hneg : wideLaurentExponential (-b) ∈ S₀)
    (p : P.candidate →ₐ[kL] kL)
    (hp : p.comp (IsScalarTower.toAlgHom kL Q₀ P.candidate) = laurentLogBasePoint kL) :
    letI : HopfAlgebra kL H₀ := widePVGroupHopf P
    ∃ (χ : normalizedGrouplikeUnits (k := kL) (H := H₀)) (c : kL), c ≠ 0 ∧
      widePVGroupNumerical P (widePVMarkedChart P p hp) (χ.val : H₀) =
        (c : ℂ) * Complex.exp (b : ℂ) := by
  letI : HopfAlgebra kL H₀ := widePVGroupHopf P
  let u := wideLaurentExponentialUnit S₀ b hb hneg
  let incl : S₀ →ₐ[R₀] T₀ := Algebra.TensorProduct.includeLeft
  let w : P.candidateˣ := Units.map (wideRamifiedStageEquiv P).toMonoidHom (Units.map incl.toMonoidHom u)
  let a : Q₀ := stage17_laurentBasePullback kL P.degree (C b * T 1)
  have hw : (w : P.candidate) = wideRamifiedStageEquiv P
      ((u : S₀) ⊗ₜ[R₀] (1 : RamifiedLogBase k₀ P.degree)) := rfl
  have hv : (w : P.candidate).val = wideRamifiedTaylor P.degree P.positive (wideLaurentExponential b) := by
    rw [hw, wideRamifiedStageEquiv_coe, wideRamifiedStageMap_scalar]
    rfl
  have hD : widePVCandidateDerivation P (w : P.candidate) = algebraMap Q₀ P.candidate a * (w : P.candidate) := by
    apply Subtype.ext
    change (widePVCandidateDerivation P (w : P.candidate)).val = algebraMap Q₀ L₀ a * (w : P.candidate).val
    rw [widePVCandidateDerivation_coe, hv, wideRamifiedTaylor_euler,
      wideLaurentExponential_euler]
    let eT := wideRamifiedTaylor P.degree P.positive
    calc
      eT (puncturedLaurentEmbedding (C b * T 1) * wideLaurentExponential b) =
          eT (puncturedLaurentEmbedding (C b * T 1)) * eT (wideLaurentExponential b) := eT.map_mul _ _
      _ = algebraMap Q₀ L₀ a * eT (wideLaurentExponential b) :=
        congrArg (fun x : L₀ => x * eT (wideLaurentExponential b))
          (wideRamifiedTaylor_laurent P.degree P.positive (C b * T 1))
  let e := widePVMarkedChart P p hp
  let j := widePVGroupNumerical P e
  have hval : j (pointTensorEval p H₀ ((widePVTorsor P).coaction (w : P.candidate))) = Complex.exp (b : ℂ) := by
    rw [← widePVMarkedChart_mk P p hp]
    change widePVGroupNumerical P e (e (Ideal.Quotient.mk _ (w : P.candidate))) = _
    rw [widePVGroupNumerical_chart, hw, widePVFiberEmbedding_prefactor]
    exact wideLaurentExponentialUnit_evaluate S₀ b hb hneg
  let X := widePVTorsor P
  let D := widePVCandidateDerivation P
  let χ := firstOrderCharacter X D (widePVTorsor_differential P) (widePVCandidate_exact_constants P) w a hD
  have hΔ := firstOrderCharacter_comul X D (widePVTorsor_differential P) (widePVCandidate_exact_constants P) w a hD
  have hε := firstOrderCharacter_counit X D (widePVTorsor_differential P) (widePVCandidate_exact_constants P) w a hD
  have hpχ := firstOrderCharacter_point X D (widePVTorsor_differential P) (widePVCandidate_exact_constants P) w a hD p
  refine ⟨⟨χ, (mem_normalizedGrouplikeUnits (k := kL) χ).mpr ⟨hΔ, hε⟩⟩,
    (p (w : P.candidate))⁻¹, inv_ne_zero (w.isUnit.map p).ne_zero, ?_⟩
  let v := pointTensorEval p H₀ (X.coaction (w : P.candidate))
  let c := (p (w : P.candidate))⁻¹
  change j (χ : H₀) = (c : ℂ) * Complex.exp (b : ℂ)
  calc
    j (χ : H₀) = j (algebraMap kL H₀ c * v) := congrArg (fun x : H₀ => j x) hpχ
    _ = j (algebraMap kL H₀ c) * j v := j.map_mul _ _
    _ = _ := congrArg₂ (· * ·) (j.commutes c) hval

end

end EValuesFactorization
