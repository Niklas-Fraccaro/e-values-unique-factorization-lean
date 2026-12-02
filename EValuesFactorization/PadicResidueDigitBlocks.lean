import EValuesFactorization.MatrixSplitAnnihilator
import EValuesFactorization.PadicScalarEulerTwist
import EValuesFactorization.SplitMatrixPrimaryBasis

/-! Separate the residue digits before an integer diagonal shear, so that
the shifted split residue lies in the disk required by Frobenius descent. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {p : ℕ} [Fact p.Prime] {K : Type*}
  [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  {d : ℕ}

set_option maxHeartbeats 1300000 in
/-- A split p-integral residue has a constant basis separating its digits.
The block-zero condition permits the integer diagonal shear. The split
small-spectrum condition is the residue input for analytic Frobenius descent.
Each shifted root is (p) times a p-integral lift, as needed to divide the
residue exponents by (p). -/
theorem exists_padicResidue_digit_block_basis_with_root_provenance (M : Matrix (Fin d) (Fin d) K)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hIntegral : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) :
    ∃ (U : (Matrix (Fin d) (Fin d) K)ˣ) (digit : Fin d → ℕ),
      let A := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (↑U : Matrix (Fin d) (Fin d) K)
      let B := A - Matrix.diagonal (fun i => (digit i : K))
      (∀ i, digit i < p) ∧ (∀ i j, digit i ≠ digit j → A i j = 0) ∧
      B.charpoly.Splits (RingHom.id K) ∧
      ∀ a ∈ B.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹) ∧
        (∃ z : ℤ_[p], (p : K) * algebraMap ℤ_[p] K z = a) ∧
        ∃ b ∈ M.charpoly.roots, ∃ digit : ℕ, digit < p ∧ a = b - (digit : K) := by
  classical
  let s := M.charpoly.roots.toFinset
  have hl (a : s) : ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = (a : K) :=
    hIntegral a (Multiset.mem_toFinset.mp a.property)
  choose z hz using hl
  choose k hlt hsmall using fun a : s => exists_padicInt_digit_sub_norm_le (z a)
  let δ (a : s) : K := k a
  have hShift (a : s) :
      algebraMap ℤ_[p] K (z a - (k a : ℤ_[p])) = (a : K) - δ a := by
    rw [map_sub, hz, map_natCast]
  have hNorm (a : s) : ‖(a : K) - δ a‖₊ ≤ ((p : ℝ≥0)⁻¹) := by
    change (↑‖(a : K) - δ a‖₊ : ℝ) ≤ (↑((p : ℝ≥0)⁻¹) : ℝ)
    rw [coe_nnnorm, NNReal.coe_inv, NNReal.coe_natCast, ← hShift, Algebra.algebraMap_eq_smul_one]
    have hBound : ‖(z a - (k a : ℤ_[p])) • (1 : K)‖ ≤ ‖z a - (k a : ℤ_[p])‖ := by
      simpa only [norm_one, mul_one] using (norm_smul_le (z a - (k a : ℤ_[p])) (1 : K))
    exact hBound.trans (hsmall a)
  obtain ⟨U, label, hZero, hAnn⟩ := exists_matrix_primary_shift_basis M hSplit
  let A := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (↑U : Matrix (Fin d) (Fin d) K)
  let B := A - Matrix.diagonal (fun i => δ (label i))
  let factor (a : s) : K[X] := (X - C ((a : K) - δ a)) ^ M.charpoly.roots.count (a : K)
  let q : K[X] := ∏ a : s, factor a
  have hB : aeval B q = 0 := hAnn δ
  have hq₀ : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
    pow_ne_zero _ (X_sub_C_ne_zero _)
  have hqSplit : q.Splits (RingHom.id K) := by
    apply Polynomial.splits_prod
    intro a _
    exact Polynomial.splits_pow (RingHom.id K) (Polynomial.splits_X_sub_C _) _
  refine ⟨U, fun i => k (label i), fun i => hlt (label i), ?_,
    matrix_charpoly_splits_of_split_annihilator B hq₀ hB hqSplit, ?_⟩
  · intro i j h
    exact hZero i j (fun he => h (congrArg k he))
  · intro a ha
    have hqa := eval_eq_zero_of_mem_charpoly_roots_of_matrix_aeval_eq_zero B hB ha
    change (∏ b : s, factor b).eval a = 0 at hqa
    rw [Polynomial.eval_prod] at hqa
    obtain ⟨b, _, hb⟩ := Finset.prod_eq_zero_iff.mp hqa
    simp only [factor, eval_pow, eval_sub, eval_X, eval_C] at hb
    have hab : a = (b : K) - δ b := sub_eq_zero.mp (pow_eq_zero_iff'.mp hb).1
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀
      (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd (z b - (k b : ℤ_[p]))).mp
      ((hsmall b).trans_lt hpinv)
    refine ⟨hab ▸ hNorm b, ⟨u, ?_⟩, b, Multiset.mem_toFinset.mp b.property, k b, hlt b, hab⟩
    rw [← map_natCast (algebraMap ℤ_[p] K), ← map_mul, ← hu, hShift, ← hab]

/-- The digit-basis endpoint for p-integral exponents. -/
theorem exists_padicResidue_digit_block_basis (M : Matrix (Fin d) (Fin d) K)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hIntegral : ∀ a ∈ M.charpoly.roots, ∃ z : ℤ_[p], algebraMap ℤ_[p] K z = a) :
    ∃ (U : (Matrix (Fin d) (Fin d) K)ˣ) (digit : Fin d → ℕ),
      let A := (↑U⁻¹ : Matrix (Fin d) (Fin d) K) * M * (↑U : Matrix (Fin d) (Fin d) K)
      let B := A - Matrix.diagonal (fun i => (digit i : K))
      (∀ i, digit i < p) ∧ (∀ i j, digit i ≠ digit j → A i j = 0) ∧
      B.charpoly.Splits (RingHom.id K) ∧
      ∀ a ∈ B.charpoly.roots, ‖a‖₊ ≤ ((p : ℝ≥0)⁻¹) ∧
        ∃ z : ℤ_[p], (p : K) * algebraMap ℤ_[p] K z = a := by
  obtain ⟨U, digit, hDigit, hZero, hSplit', hRoots⟩ :=
    exists_padicResidue_digit_block_basis_with_root_provenance M hSplit hIntegral
  exact ⟨U, digit, hDigit, hZero, hSplit', fun a ha => ⟨(hRoots a ha).1, (hRoots a ha).2.1⟩⟩

end EValuesFactorization
