import EValuesFactorization.FormalLaurentScalarODE
import Mathlib.Data.Matrix.Basic

/-! Polynomial Laurent Euler frames generate finite rational differential spans. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix Polynomial BigOperators

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 850000 in
/-- The entries of a cleared Euler frame generate an ordinary differential
space over the rational function field. This applies to any constant residue. -/
theorem exists_laurentDifferentialSpan_of_clearedEuler
    (T : K[X]) (hT : T ≠ 0) (U : Matrix ι ι K[X])
    (Y : Matrix ι ι K⸨X⸩) (M : Matrix ι ι K)
    (hY : algebraMap K[X] K⸨X⸩ T • (Y.map laurentEuler + Y * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (algebraMap K[X] K⸨X⸩).mapMatrix U * Y) :
    ∃ W : Submodule (RatFunc K) K⸨X⸩, FiniteDimensional (RatFunc K) W ∧
      (∀ x ∈ W, laurentOrdinaryDerivation x ∈ W) ∧ ∀ i j, Y i j ∈ W := by
  classical
  let R := RatFunc K
  let L := LaurentSeries K
  let W := Submodule.span R (Set.range fun ij : ι × ι => Y ij.1 ij.2)
  have hEntries (i j : ι) : Y i j ∈ W := Submodule.subset_span ⟨(i, j), rfl⟩
  refine ⟨W, FiniteDimensional.span_of_finite R (Set.finite_range _), ?_, hEntries⟩
  intro x hx
  apply laurentOrdinaryDerivation_mem_span (fun ij : ι × ι => Y ij.1 ij.2) _ hx
  rintro ⟨i, j⟩
  let t : R := algebraMap K[X] R T
  let u (i l : ι) : R := algebraMap K[X] R (U i l)
  let c (l j : ι) : R := algebraMap K R (M l j)
  have ht : t ≠ 0 := fun h => hT ((RatFunc.algebraMap_injective K) (h.trans (map_zero _).symm))
  have hPoly (p : K[X]) : algebraMap R L (algebraMap K[X] R p) = algebraMap K[X] L p :=
    (IsScalarTower.algebraMap_apply K[X] R L p).symm
  have hC (m : K) : algebraMap R L (algebraMap K R m) = HahnSeries.C m := by
    change ((algebraMap K R m : R) : L) = HahnSeries.C m
    rw [RatFunc.algebraMap_eq_C, RatFunc.coe_C]
  let Uj : L := ∑ l, u i l • Y l j
  let Mj : L := ∑ l, c l j • Y i l
  have hCleared : t • (laurentEuler (Y i j) + Mj) = Uj := by
    have hUj : Uj = ∑ l, algebraMap K[X] L (U i l) * Y l j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def, show algebraMap R L (u i l) = _ from hPoly (U i l)]
    have hMj : Mj = ∑ l, Y i l * HahnSeries.C (M l j) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def, show algebraMap R L (c l j) = _ from hC (M l j), mul_comm]
    have h := congrArg (fun A : Matrix ι ι L => A i j) hY
    change (algebraMap K[X] L T • (Y.map laurentEuler +
      Y * (HahnSeries.C : K →+* L).mapMatrix M)) i j = _ at h
    rw [Algebra.smul_def, show algebraMap R L t = _ from hPoly T, hMj, hUj]
    simpa only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
      RingHom.mapMatrix_apply, smul_eq_mul] using h
  have hE : laurentEuler (Y i j) = t⁻¹ • Uj - Mj := by
    rw [← hCleared, ← mul_smul, inv_mul_cancel₀ ht, one_smul, add_sub_cancel_right]
  have hEMem : laurentEuler (Y i j) ∈ W := by
    rw [hE]
    exact W.sub_mem (W.smul_mem t⁻¹ (W.sum_mem fun l _ => W.smul_mem _ (hEntries l j)))
      (W.sum_mem fun l _ => W.smul_mem _ (hEntries i l))
  have hX : algebraMap R L ((RatFunc.X : R)⁻¹) = single (-1 : ℤ) (1 : K) := by
    rw [map_inv₀]
    change (((RatFunc.X : R) : L)⁻¹) = _
    rw [RatFunc.coe_X, ← RatFunc.single_inv _ one_ne_zero, inv_one]
  change single (-1 : ℤ) (1 : K) * laurentEuler (Y i j) ∈ W
  rw [← hX, ← Algebra.smul_def]
  exact W.smul_mem _ hEMem

end EValuesFactorization
