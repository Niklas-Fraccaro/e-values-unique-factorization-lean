import EValuesFactorization.FiniteDifferentialStages
import Mathlib.RingTheory.Flat.Basic

/-! Flatness of the actual differential Laurent stages over the Laurent line. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped WideE TensorProduct

private theorem flat_of_noZeroSMulDivisors_of_principal
    {R M : Type*} [CommRing R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M] : Module.Flat R M := by
  apply Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr
  intro I _
  let a := Submodule.IsPrincipal.generator I
  have hi : Ideal.span {a} = I := Submodule.IsPrincipal.span_singleton_generator I
  have ha : a ∈ I := hi ▸ Ideal.mem_span_singleton_self a
  let b : I := ⟨a, ha⟩
  have hrepr (x : I ⊗[R] M) : ∃ m : M, x = b ⊗ₜ[R] m := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul i m =>
      have hmem : (i : R) ∈ Ideal.span {a} := hi.symm ▸ i.property
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
      have hcb : i = c • b := Subtype.ext (by simpa [b, smul_eq_mul, mul_comm] using hc)
      exact ⟨c • m, by rw [hcb, TensorProduct.smul_tmul, TensorProduct.tmul_smul]⟩
    | add x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨n, rfl⟩ := hy
      exact ⟨m + n, (TensorProduct.tmul_add _ _ _).symm⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨m, rfl⟩ := hrepr x
  change a • m = 0 at hx
  rcases smul_eq_zero.mp hx with h | h
  · have hb : b = 0 := Subtype.ext h
    simp [hb]
  · simp [h]

local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex

set_option synthInstance.maxHeartbeats 120000 in
private theorem noZeroSMulDivisors_widePunctured : NoZeroSMulDivisors R₀ WidePunctured := by
  refine ⟨fun {r u} h => ?_⟩
  obtain ⟨M, hfg, hu, hD⟩ := exists_wideDifferentialSpan u
  let d := StrictEUnit.restrictConnection M widePuncturedDerivation.toLinearMap hD
  letI : Module.Finite R₀ M := Module.Finite.iff_fg.mpr hfg
  letI : Module.Free R₀ M := finiteLaurentDifferentialModuleFree d
    (StrictEUnit.restrictConnection_leibniz laurentDerivation M widePuncturedDerivation.toLinearMap
      hD widePuncturedDerivation_smul)
  letI := (Module.Free.chooseBasis R₀ M).noZeroSMulDivisors
  have hm : r • (⟨u, hu⟩ : M) = 0 := Subtype.ext h
  exact (smul_eq_zero.mp hm).imp id (congrArg Subtype.val)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- The coordinate algebra of each actual Laurent stage is flat over the
Laurent polynomial base. -/
theorem wideStage_flat (S : Subalgebra R₀ WidePunctured) : Module.Flat R₀ S := by
  letI := noZeroSMulDivisors_widePunctured
  letI : NoZeroSMulDivisors R₀ S := ⟨fun {r u} h =>
    (smul_eq_zero.mp (congrArg Subtype.val h : r • (u : WidePunctured) = 0)).imp id Subtype.ext⟩
  letI := StrictEUnit.laurentPolynomial_isPrincipalIdealRing WideE.AlgebraicComplex
  exact flat_of_noZeroSMulDivisors_of_principal (R := R₀) (M := S)

end

end EValuesFactorization
