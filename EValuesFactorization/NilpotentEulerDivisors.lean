import EValuesFactorization.EulerCommutatorSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Unit divisors for the Frobenius descent of a nilpotent Euler system. -/

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Every shifted commutator determinant of a nilpotent residue has unit
norm at a scalar of unit norm. -/
theorem norm_det_scalar_sub_eulerCommutatorMatrix_eq_one_of_isNilpotent
    (M : Matrix ι ι K) (hM : IsNilpotent M) (z : K) (hz : ‖z‖ = 1) :
    ‖(Matrix.scalar (ι × ι) z - eulerCommutatorMatrix M).det‖ = 1 := by
  classical
  let D := eulerCommutatorMatrix M
  have hMChar : M.charpoly = X ^ Fintype.card ι :=
    sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (M.isNilpotent_charpoly_sub_pow_of_isNilpotent hM))
  have hMSplit : M.charpoly.Splits (RingHom.id K) := by
    rw [hMChar]
    exact Polynomial.splits_X_pow _ _
  have hRootM (a : K) (ha : a ∈ M.charpoly.roots) : a = 0 := by
    rw [hMChar, Polynomial.roots_X_pow] at ha
    rcases (by simpa using ha : Fintype.card ι ≠ 0 ∧ a = 0) with ⟨_, h⟩
    exact h
  obtain ⟨hSplitD, hDifference⟩ := eulerCommutatorMatrix_splits_and_root_differences M hMSplit
  let roots := D.charpoly.roots.toList
  have hRoot (k : Fin roots.length) : roots.get k = 0 := by
    have hk : roots.get k ∈ D.charpoly.roots :=
      Multiset.mem_toList.mp (List.get_mem roots k)
    obtain ⟨a, ha, b, hb, hab⟩ := hDifference _ hk
    rw [hab, hRootM a ha, hRootM b hb, sub_zero]
  have hChar : D.charpoly = ∏ k : Fin roots.length, (X - C (roots.get k)) := by
    rw [← List.prod_ofFn]
    change D.charpoly = (List.ofFn (fun k : Fin roots.length => X - C roots[(k : ℕ)])).prod
    rw [List.ofFn_getElem_eq_map roots (fun x : K => X - C x)]
    rw [Polynomial.eq_prod_roots_of_monic_of_splits_id D.charpoly_monic hSplitD]
    conv_lhs => rw [← Multiset.coe_toList D.charpoly.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  change ‖(Matrix.scalar (ι × ι) z - D).det‖ = 1
  rw [det_scalar_sub_eq_eval_charpoly, hChar, eval_prod, norm_prod]
  simp only [hRoot, map_zero, sub_zero, eval_X, hz, Finset.prod_const_one]

end EValuesFactorization
