import EValuesFactorization.MatrixSplitAnnihilator
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Division of the shifted residue by the Frobenius degree preserves splitting
and integral exponent lifts. -/

noncomputable section

open Polynomial

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [Field K] [CharZero K] [Algebra ℤ_[p] K] {d : ℕ}

/-- If the roots of a split residue are (p) times lifted p-adic integers,
division of the matrix by (p) gives split residue with integral lifts. -/
theorem padicResidue_invPrime_splits_and_integral_with_root_provenance (B : Matrix (Fin d) (Fin d) K)
    (hSplit : B.charpoly.Splits (RingHom.id K))
    (hLifts : ∀ a ∈ B.charpoly.roots, ∃ z : ℤ_[p], (p : K) * algebraMap ℤ_[p] K z = a) :
    let D : Matrix (Fin d) (Fin d) K := (p : K)⁻¹ • B
    D.charpoly.Splits (RingHom.id K) ∧
      ∀ a ∈ D.charpoly.roots, (∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) ∧
        (p : K) * a ∈ B.charpoly.roots := by
  let D : Matrix (Fin d) (Fin d) K := (p : K)⁻¹ • B
  let f : K[X] := C (p : K) * X
  let q := B.charpoly.comp f
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hfDegree : f.degree = 1 := Polynomial.degree_C_mul_X hp
  have hq₀ : q ≠ 0 := by
    intro hq
    have hfC := ((Polynomial.comp_eq_zero_iff.mp hq).resolve_left B.charpoly_monic.ne_zero).2
    have hc : f.degree ≤ 0 := hfC.symm ▸ Polynomial.degree_C_le
    rw [hfDegree] at hc
    exact (by decide : ¬ (1 : WithBot ℕ) ≤ 0) hc
  have hqSplit : q.Splits (RingHom.id K) := by
    have hf : (f.map (RingHom.id K)).degree = 1 := by rw [Polynomial.map_id, hfDegree]
    exact (Polynomial.splits_iff_comp_splits_of_degree_eq_one hf).mp hSplit
  have hEval : aeval D f = B := by
    simp only [f, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, D, smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hAnn : aeval D q = 0 := by
    change aeval D (B.charpoly.comp f) = 0
    rw [Polynomial.aeval_comp, hEval]
    exact B.aeval_self_charpoly
  refine ⟨matrix_charpoly_splits_of_split_annihilator D hq₀ hAnn hqSplit, ?_⟩
  intro a ha
  have hqa := eval_eq_zero_of_mem_charpoly_roots_of_matrix_aeval_eq_zero D hAnn ha
  have hpa : (p : K) * a ∈ B.charpoly.roots := (mem_roots B.charpoly_monic.ne_zero).mpr (by
    simpa only [q, Polynomial.eval_comp, f, eval_mul, eval_C, eval_X] using hqa)
  obtain ⟨z, hz⟩ := hLifts _ hpa
  exact ⟨⟨z, mul_left_cancel₀ hp hz⟩, hpa⟩

/-- Division by the Frobenius degree preserves splitting and integral lifts. -/
theorem padicResidue_invPrime_splits_and_integral (B : Matrix (Fin d) (Fin d) K)
    (hSplit : B.charpoly.Splits (RingHom.id K))
    (hLifts : ∀ a ∈ B.charpoly.roots, ∃ z : ℤ_[p], (p : K) * algebraMap ℤ_[p] K z = a) :
    let D : Matrix (Fin d) (Fin d) K := (p : K)⁻¹ • B
    D.charpoly.Splits (RingHom.id K) ∧
      ∀ a ∈ D.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a := by
  obtain ⟨hSplit', hRoots⟩ :=
    padicResidue_invPrime_splits_and_integral_with_root_provenance B hSplit hLifts
  exact ⟨hSplit', fun a ha => (hRoots a ha).1⟩

end EValuesFactorization
