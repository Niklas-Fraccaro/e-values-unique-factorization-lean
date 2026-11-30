import EValuesFactorization.Lattice
import Mathlib.RingTheory.Localization.Integer

/-! The integral basis of a finite exponent lattice is rationally independent
in the ambient field. -/

namespace EValuesFactorization

noncomputable section

open scoped nonZeroDivisors

private theorem rationalLinearIndependent_of_integer
    {M I : Type*} [AddCommGroup M] [Module ℚ M] [Fintype I] {v : I → M}
    (hv : LinearIndependent ℤ v) : LinearIndependent ℚ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  choose a ha using hd
  have hzero : ∑ i, a i • v i = 0 := by
    calc
      ∑ i, a i • v i = (d : ℤ) • ∑ i, c i • v i := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← IsScalarTower.algebraMap_smul ℚ, ha, smul_assoc]
      _ = 0 := by rw [hc, smul_zero]
  have ha0 := Fintype.linearIndependent_iff.mp hv a hzero j
  have hz : (d : ℤ) • c j = 0 := by rw [← ha j, ha0, map_zero]
  exact (smul_eq_zero.mp hz).resolve_left (nonZeroDivisors.ne_zero d.property)

local notation "k₀" => WideE.AlgebraicComplex

set_option synthInstance.maxHeartbeats 120000 in
/-- A finite exponential lattice is the integral span of rationally independent
phases. -/
theorem exists_rationallyIndependent_exponentBasis (H : AddSubgroup k₀) (hH : H.FG) :
    ∃ (n : ℕ) (v : Fin n → k₀), LinearIndependent ℚ v ∧
      ∀ a : k₀, a ∈ H ↔ a ∈ Submodule.span ℤ (Set.range v) := by
  letI : NoZeroSMulDivisors ℤ k₀ := NoZeroSMulDivisors.int_of_charZero k₀ k₀
  obtain ⟨n, ⟨b⟩⟩ := addSubgroup_exists_fin_basis H hH
  let i : H →ₗ[ℤ] k₀ := H.subtype.toIntLinearMap
  let v (j : Fin n) := i (b j)
  have hi : Function.Injective i := Subtype.val_injective
  refine ⟨n, v, rationalLinearIndependent_of_integer
    (b.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr hi)), ?_⟩
  intro x
  constructor
  · intro hx
    have he : (∑ j, b.repr ⟨x, hx⟩ j • v j) = x := by
      simpa only [v, map_sum, map_smul] using congrArg i (b.sum_repr ⟨x, hx⟩)
    rw [← he]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hx
    have hle : Submodule.span ℤ (Set.range v) ≤ H.toIntSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b j).property)
    exact hle hx

end

end EValuesFactorization
