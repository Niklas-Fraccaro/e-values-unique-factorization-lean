import EValuesFactorization.WideFrobeniusAlgebra
import ActualStrictEFrameAvailability

/-! A strict arithmetic frame realizes its prefactor algebra in the actual
strict Laurent E-functions. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped WideE

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex

set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 120000

private theorem hasStrictNumerator_puncturedLaurentEmbedding (a : R₀) :
    HasStrictNumerator (puncturedLaurentEmbedding a).val := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow a
  let f : ℂ → ℂ := fun z => p.eval₂ (algebraMap WideE.AlgebraicComplex ℂ) z
  have hf : IsStrictEFunction f := strictEFunction_polynomialEvaluation p
  refine ⟨f, hf, n, ?_⟩
  intro z
  have h := stage17_laurent_clearing_evaluation k₀ a p n hp z
  change puncturedEvaluation z (puncturedLaurentEmbedding a) = f z / (z : ℂ) ^ n
  rw [puncturedLaurentEmbedding_eval]
  exact (eq_div_iff (pow_ne_zero _ z.ne_zero)).mpr (by rw [mul_comm]; exact h.symm)

/-- The actual strict Laurent algebra as a subalgebra of the broad Laurent algebra. -/
def strictInWideLaurent : Subalgebra R₀ WidePunctured where
  carrier := {u | HasStrictNumerator u.val}
  zero_mem' := strictPuncturedAlgebra.zero_mem
  one_mem' := strictPuncturedAlgebra.one_mem
  add_mem' := fun hu hv => strictPuncturedAlgebra.add_mem hu hv
  mul_mem' := fun hu hv => strictPuncturedAlgebra.mul_mem hu hv
  algebraMap_mem' := hasStrictNumerator_puncturedLaurentEmbedding

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def strictFrame_toBroad (F : Stage27ArithmeticFrame k₀ ι) : BroadArithmeticFrame ι where
  system := F.B
  residue := F.M
  amplitudes := F.F
  broad := fun i j => isWideEFunction_of_strict (F.strict i j)
  rational_spectrum := F.rational
  frame_equation := F.relation
  invertible_at_one := F.invertible_at_one

/-- Each strict prefactor stage, including its determinant inverse, consists
of actual strict Laurent E-functions. -/
theorem strictFrame_algebra_le_strictInWide (F : Stage27ArithmeticFrame k₀ ι) :
    wideFrobeniusAlgebra (strictFrame_toBroad F) ≤ strictInWideLaurent := by
  let B := strictFrame_toBroad F
  apply Algebra.adjoin_le
  intro u hu
  change u ∈ insert ((wideFrobeniusDetUnit B)⁻¹ : WidePuncturedˣ).val
    (Set.range fun ab : ι × ι => wideFrobeniusMatrix B ab.1 ab.2) at hu
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨⟨i, j⟩, rfl⟩
  · exact wideFrobeniusDetUnit_inv_strict B
  · exact ⟨(F.F i j).val.val, F.strict i j, 0, fun z => by simp [wideFrobeniusMatrix, B, strictFrame_toBroad]⟩

end

end EValuesFactorization
