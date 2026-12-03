import EValuesFactorization.WidePVGroup
import EValuesFactorization.FormalCoverDifferential
import EValuesFactorization.TateLaurentTaylor

/-! The origin realization of the actual wide candidate lands before the
logarithmic fraction field. -/

noncomputable section

open StrictEUnit WideEIntegralClosed
open scoped LaurentSeries Polynomial WideE

namespace EValuesFactorization

local notation "κ" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "Q" => LaurentLogBase κ
local notation "L" => RatFunc (LaurentSeries κ)
local notation "B" => (LaurentSeries κ)[X]

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : BroadArithmeticFrame ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra (IntermediateField.toSubfield (algebraicClosure ℚ ℂ)))}
  (W : RamifiedFundamental F Y)

local instance wideOriginCandidateRing : CommRing W.candidate := W.candidate.toCommRing
local instance wideOriginCandidateGround : Algebra κ W.candidate :=
  (W.candidate.restrictScalars κ).algebra

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The point before adjoining inverses of logarithmic polynomials is
horizontal and its ambient image is the prescribed inclusion. -/
theorem exists_widePVCandidateOriginPoint :
    ∃ b : W.candidate →ₐ[κ] B,
      (∀ a, formalLaurentLogDerivation W.degree (b a) = b (widePVCandidateDerivation W a)) ∧
      ∀ a, stage38_logAmbient (b a) = (a : L) := by
  let j₀ : Q →+* B := laurentLogToSeriesPolynomial
  let j : Q →ₐ[κ] B := Polynomial.mapAlgHom laurentPolynomialToSeries
  letI baseOnSeries : Algebra Q B := @RingHom.toAlgebra Q B inferInstance inferInstance j₀
  letI : SMul Q B := baseOnSeries.toSMul
  have hBase (a : κ) : algebraMap κ B a = j₀ (algebraMap κ Q a) := (j.commutes a).symm
  letI : IsScalarTower κ Q B :=
    @IsScalarTower.of_algebraMap_eq κ Q B inferInstance inferInstance inferInstance
      inferInstance baseOnSeries inferInstance hBase
  let e : B →ₐ[Q] L :=
    { (stage38_logAmbient : B →ₐ[κ] L).toRingHom with commutes' := fun _ => rfl }
  have he : Function.Injective e := stage38_logAmbient_injective
  have hImage : W.candidate ≤ e.range := by
    rw [wideFrobeniusCandidate_eq_adjoin W]
    apply Algebra.adjoin_le
    rintro x ⟨s, _, rfl⟩
    refine ⟨Polynomial.C (TateDisk.formalLaurentExpand κ W.degree (Nat.pos_of_ne_zero W.positive)
      (wideLaurentTaylor s)), ?_⟩
    change (algebraMap B L) (Polynomial.C (TateDisk.formalLaurentExpand κ W.degree
      (Nat.pos_of_ne_zero W.positive) (wideLaurentTaylor s))) = wideRamifiedTaylor W.degree W.positive s
    rw [RatFunc.algebraMap_C]
    rfl
  let b₀ :=
    (AlgEquiv.ofInjective e he).symm.toAlgHom.comp (Subalgebra.inclusion hImage)
  let b := b₀.restrictScalars κ
  have hb (a : W.candidate) : stage38_logAmbient (b a) = (a : L) := by
    change ((AlgEquiv.ofInjective e he) ((AlgEquiv.ofInjective e he).symm
      (Subalgebra.inclusion hImage a)) : L) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  refine ⟨b, fun a => ?_, hb⟩
  apply stage38_logAmbient_injective
  change algebraMap B L (formalLaurentLogDerivation W.degree (b a)) =
    algebraMap B L (b (widePVCandidateDerivation W a))
  have hb' (a : W.candidate) : algebraMap B L (b a) = (a : L) := hb a
  rw [← formalLaurentLogDerivation_to_field W.degree W.positive, hb', hb',
    widePVCandidateDerivation_coe]

end EValuesFactorization
