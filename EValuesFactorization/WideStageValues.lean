import EValuesFactorization.FiniteDifferentialStages

/-! The numerical images of the differential Laurent stages are actual
finite-type subalgebras of the wide E-value ring. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

/-- The embedded value algebra of a differential Laurent stage. -/
def wideStageValues (S : Subalgebra R₀ WidePunctured) : Subalgebra k₀ ℂ :=
  (S.restrictScalars k₀).map (puncturedEvaluation 1)

theorem wideStageValues_mono :
    Monotone wideStageValues := fun _ _ h => Subalgebra.map_mono h

theorem wideStageValues_le (S : Subalgebra R₀ WidePunctured) :
    (wideStageValues S).toSubring ≤ WideE.valueSubring := by
  rintro _ ⟨f, _, rfl⟩
  exact (wideLaurentEvaluation f).property

private theorem wideStageValues_algebraMap (r : R₀) :
    puncturedEvaluation 1 (algebraMap R₀ WidePunctured r) = (evalAtOne k₀ r : ℂ) := by
  change puncturedEvaluation 1 (puncturedLaurentEmbedding r) = _
  rw [puncturedLaurentEmbedding_eval]
  induction r using LaurentPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, IntermediateField.coe_add]
  | C_mul_T n a => simp [evalAtOne_C]

theorem wideStageValues_fg (S : Subalgebra R₀ WidePunctured) (hS : S.FG) :
    (wideStageValues S).FG := by
  classical
  obtain ⟨s, hs⟩ := hS
  let e := puncturedEvaluation (1 : ℂˣ)
  let T := Algebra.adjoin k₀ ((s.image e : Finset ℂ) : Set ℂ)
  refine ⟨s.image e, ?_⟩
  change T = wideStageValues S
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨u, hs ▸ Algebra.subset_adjoin hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    change u ∈ S at hu
    rw [← hs] at hu
    induction hu using Algebra.adjoin_induction with
    | mem u hu => exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hu))
    | algebraMap r =>
      change puncturedEvaluation 1 (algebraMap R₀ WidePunctured r) ∈ T
      rw [wideStageValues_algebraMap]
      exact T.algebraMap_mem (evalAtOne k₀ r)
    | add x y _ _ hx hy => exact (map_add e x y).symm ▸ T.add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul e x y).symm ▸ T.mul_mem hx hy

/-- The numerical images of the actual stages exhaust the wide value ring. -/
theorem exists_wideValueStages :
    ∃ A : ℕ → Subalgebra k₀ ℂ, Monotone A ∧ (∀ n, (A n).FG) ∧
      (∀ n, (A n).toSubring ≤ WideE.valueSubring) ∧
      ∀ z : WideE.valueSubring, ∃ n, z.val ∈ A n := by
  obtain ⟨S, hS, hfg, _, hcover⟩ := exists_wideDifferentialStages
  refine ⟨fun n => wideStageValues (S n), wideStageValues_mono.comp hS,
    fun n => wideStageValues_fg _ (hfg n), fun n => wideStageValues_le _, ?_⟩
  intro z
  obtain ⟨u, rfl⟩ := wideLaurentEvaluation_surjective z
  obtain ⟨n, hn⟩ := hcover u
  exact ⟨n, u, hn, rfl⟩

end

end EValuesFactorization
