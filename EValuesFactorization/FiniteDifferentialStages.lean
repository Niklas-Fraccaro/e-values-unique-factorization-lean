import EValuesFactorization.ValueCountability
import EValuesFactorization.ValueStageFiber
import Mathlib.RingTheory.FiniteType

/-! A cofinal sequence of actual finitely generated differential Laurent algebras.
The Picard–Vessiot torsor structure requires additional information about the stages. -/

namespace EValuesFactorization

noncomputable section

open WideE LaurentPolynomial
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "D" => widePuncturedDerivation

set_option synthInstance.maxHeartbeats 120000 in
/-- Every Laurent E-function lies in a finitely generated differential module. -/
theorem exists_wideDifferentialSpan (u : WidePunctured) :
    ∃ M : Submodule R₀ WidePunctured, M.FG ∧ u ∈ M ∧ ∀ x ∈ M, D x ∈ M := by
  obtain ⟨f, hf, n, hn⟩ := u.property
  by_cases hf₀ : f = 0
  · have h : u = 0 := Subtype.ext (funext fun z => by simp [hn z, hf₀])
    refine ⟨⊥, Submodule.fg_bot, by simp [h], fun x hx => ?_⟩
    rw [Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨M, hfg, hmem, hstable⟩ := wideFiniteSpan_of_operator hf
    (wideLaurentOperatorExistence f hf hf₀)
  have h : u = (T (-(n : ℤ)) : R₀) • restrictWide hf := by
    apply Subtype.ext
    funext z
    change u.val z = puncturedEvaluation z ((T (-(n : ℤ)) : R₀) • restrictWide hf)
    rw [hn z, puncturedEvaluation_smul, eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_natCast, Units.val_pow_eq_pow_val, puncturedEvaluation_apply,
      restrictWide_apply, div_eq_mul_inv, mul_comm]
  exact ⟨M, hfg, h ▸ M.smul_mem _ hmem, hstable⟩

private theorem adjoin_fg_of_fg (M : Submodule R₀ WidePunctured) (hM : M.FG) :
    (Algebra.adjoin R₀ (M : Set WidePunctured)).FG := by
  obtain ⟨s, hs⟩ := hM
  use s
  apply le_antisymm
  · exact Algebra.adjoin_mono (by rw [← hs]; exact Submodule.subset_span)
  · apply Algebra.adjoin_le
    change M ≤ (Algebra.adjoin R₀ (s : Set WidePunctured)).toSubmodule
    rw [← hs]
    exact Submodule.span_le.mpr (Algebra.subset_adjoin (R := R₀))

private theorem exists_exhaustion_of_finite_stable_spans
    {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Countable M]
    (δ : M →+ M)
    (h : ∀ x : M, ∃ U : Submodule R M, U.FG ∧ x ∈ U ∧ ∀ y ∈ U, δ y ∈ U) :
    ∃ N : ℕ → Submodule R M, Monotone N ∧ (∀ n, (N n).FG) ∧
      (∀ n y, y ∈ N n → δ y ∈ N n) ∧ ∀ y : M, ∃ n, y ∈ N n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat M
  choose U hfg hmem hstable using fun n => h (f n)
  let N : ℕ → Submodule R M := Nat.rec (U 0) fun n V => V ⊔ U (n + 1)
  have hN : Monotone N := monotone_nat_of_le_succ fun n => by
    change N n ≤ N n ⊔ U (n + 1)
    exact le_sup_left
  have hNfg (n : ℕ) : (N n).FG := by
    induction n with
    | zero => exact hfg 0
    | succ n ih => exact ih.sup (hfg (n + 1))
  have hNstable (n : ℕ) : ∀ u ∈ N n, δ u ∈ N n := by
    induction n with
    | zero => exact hstable 0
    | succ n ih =>
      intro u hu
      change u ∈ N n ⊔ U (n + 1) at hu
      change δ u ∈ N n ⊔ U (n + 1)
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_, ih _ ha, _, hstable _ _ hb, rfl⟩
  refine ⟨N, hN, hNfg, hNstable, ?_⟩
  intro u
  obtain ⟨n, rfl⟩ := hf u
  refine ⟨n, ?_⟩
  cases n with
  | zero => exact hmem 0
  | succ n => exact (le_sup_right : U (n + 1) ≤ N n ⊔ U (n + 1)) (hmem (n + 1))

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
/-- Actual wide Laurent functions are exhausted by nested finite differential algebras. -/
theorem exists_wideDifferentialStages :
    ∃ S : ℕ → Subalgebra R₀ WidePunctured, Monotone S ∧
      (∀ n, (S n).FG) ∧ (∀ n x, x ∈ S n → D x ∈ S n) ∧
      ∀ u : WidePunctured, ∃ n, u ∈ S n := by
  letI : Countable WidePunctured := widePunctured_countable
  obtain ⟨N, hN, hfg, hstable, hcover⟩ := exists_exhaustion_of_finite_stable_spans
    (R := R₀) (D).toLinearMap.toAddMonoidHom exists_wideDifferentialSpan
  let S (n : ℕ) : Subalgebra R₀ WidePunctured := Algebra.adjoin R₀ (N n : Set WidePunctured)
  refine ⟨S, fun _ _ h => Algebra.adjoin_mono (hN h), fun n => adjoin_fg_of_fg (N n) (hfg n),
    fun n => widePunctured_adjoin_stable _ (fun u hu => Algebra.subset_adjoin (hstable n u hu)), ?_⟩
  intro u
  obtain ⟨n, hn⟩ := hcover u
  exact ⟨n, Algebra.subset_adjoin hn⟩

end

end EValuesFactorization
