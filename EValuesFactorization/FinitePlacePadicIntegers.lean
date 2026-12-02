import EValuesFactorization.NumberFieldPadicCompletion
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Integral p-adic scalars in the completion at a finite place. -/

noncomputable section

open NumberField

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)

local notation "pᵥ" => finitePlaceRationalPrime v
local notation "Kᵥ" => FinitePlacePadicCompletion v

instance finitePlacePadicCompletion_padicIntAlgebra : Algebra ℤ_[pᵥ] Kᵥ :=
  ((algebraMap ℚ_[pᵥ] Kᵥ).comp (algebraMap ℤ_[pᵥ] ℚ_[pᵥ])).toAlgebra

theorem finitePlacePadicCompletion_padicIntAlgebraMap (z : ℤ_[pᵥ]) :
    algebraMap ℤ_[pᵥ] Kᵥ z = algebraMap ℚ_[pᵥ] Kᵥ (z : ℚ_[pᵥ]) := rfl

instance finitePlacePadicCompletion_padicIntBoundedSMul : IsBoundedSMul ℤ_[pᵥ] Kᵥ :=
  IsBoundedSMul.of_norm_smul_le fun z a => by
    rw [Algebra.smul_def, finitePlacePadicCompletion_padicIntAlgebraMap, norm_mul,
      norm_algebraMap' Kᵥ]
    rfl

/-- A rational number in the unit ball at a finite place comes from its
ring of rational p-adic integers in the normalized completion. -/
theorem exists_padicInt_eq_finitePlacePadicEmbedding {a : K} (ha : v a ≤ 1)
    {q : ℚ} (hq : (q : K) = a) :
    ∃ z : ℤ_[pᵥ], algebraMap ℤ_[pᵥ] Kᵥ z = finitePlacePadicEmbedding v a := by
  have hEq : algebraMap ℚ_[pᵥ] Kᵥ (q : ℚ_[pᵥ]) = finitePlacePadicEmbedding v a := by
    rw [← hq, map_ratCast, map_ratCast]
  have hNorm := (norm_finitePlacePadicEmbedding_le_one_iff v a).mpr ha
  rw [← hEq, norm_algebraMap' Kᵥ] at hNorm
  exact ⟨⟨(q : ℚ_[pᵥ]), hNorm⟩,
    (finitePlacePadicCompletion_padicIntAlgebraMap v _).trans hEq⟩

end EValuesFactorization
