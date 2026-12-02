import LaurentOrdinaryDerivation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Splits

/-! Coefficientwise transport of Laurent Euler systems and their split residues. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries PowerSeries Polynomial

namespace EValuesFactorization

variable {K L : Type*} [Field K] [Field L]

/-- Extend a field homomorphism coefficientwise to formal Laurent series. -/
def laurentSeriesMap (f : K →+* L) : K⸨X⸩ →+* L⸨X⸩ where
  toFun x := x.map f
  map_zero' := by ext n; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_add' x y := by ext n; simp [HahnSeries.coeff_add]
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp]
theorem laurentSeriesMap_coeff (f : K →+* L) (x : K⸨X⸩) (n : ℤ) :
    (laurentSeriesMap f x).coeff n = f (x.coeff n) := rfl

theorem laurentSeriesMap_injective (f : K →+* L) :
    Function.Injective (laurentSeriesMap f) := by
  intro x y h
  ext n
  exact f.injective (congrArg (fun z : L⸨X⸩ => z.coeff n) h)

@[simp]
theorem laurentSeriesMap_single (f : K →+* L) (n : ℤ) (a : K) :
    laurentSeriesMap f (single n a) = single n (f a) := by
  ext m
  by_cases hm : m = n <;> simp [HahnSeries.coeff_single, hm]

@[simp]
theorem laurentSeriesMap_C (f : K →+* L) (a : K) :
    laurentSeriesMap f (HahnSeries.C a : K⸨X⸩) = HahnSeries.C (f a) := by
  simp [HahnSeries.C_apply]

@[simp]
theorem laurentSeriesMap_euler (f : K →+* L) (x : K⸨X⸩) :
    laurentSeriesMap f (laurentEuler x) = laurentEuler (laurentSeriesMap f x) := by
  ext n
  simp [laurentEuler_coeff]

@[simp]
theorem laurentSeriesMap_ofPowerSeries (f : K →+* L) (x : K⟦X⟧) :
    laurentSeriesMap f (ofPowerSeries ℤ K x) = ofPowerSeries ℤ L (PowerSeries.map f x) := by
  ext n
  rw [laurentSeriesMap_coeff]
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  · rw [powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hn),
      powerSeries_laurent_coeff_neg _ _ (lt_of_not_ge hn), map_zero]

@[simp]
theorem laurentSeriesMap_polynomial (f : K →+* L) (T : K[X]) :
    laurentSeriesMap f (algebraMap K[X] K⸨X⸩ T) =
      algebraMap L[X] L⸨X⸩ (T.map f) := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.algebraMap_hahnSeries_apply,
    laurentSeriesMap_ofPowerSeries, Polynomial.polynomial_map_coe]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficientwise transport preserves a Laurent Euler equation with its
original polynomial clearing denominator and monomial factor. -/
theorem map_clearedLaurentEuler_equation (f : K →+* L)
    (T : K[X]) (U : Matrix ι ι K[X]) (Y : Matrix ι ι K⸨X⸩)
    (M : Matrix ι ι K) (m : ℤ)
    (hY : (algebraMap K[X] K⸨X⸩ T) •
        (Y.map laurentEuler + Y * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (single m (1 : K)) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y)) :
    (algebraMap L[X] L⸨X⸩ (T.map f)) •
        (((laurentSeriesMap f).mapMatrix Y).map laurentEuler +
          (laurentSeriesMap f).mapMatrix Y *
            (HahnSeries.C : L →+* L⸨X⸩).mapMatrix (f.mapMatrix M)) =
      (single m (1 : L)) • ((algebraMap L[X] L⸨X⸩).mapMatrix
        ((Polynomial.mapRingHom f).mapMatrix U) * (laurentSeriesMap f).mapMatrix Y) := by
  let e := laurentSeriesMap f
  let Φ := e.mapMatrix (m := ι)
  have hSmul (x : K⸨X⸩) (A : Matrix ι ι K⸨X⸩) : Φ (x • A) = e x • Φ A := by
    apply Matrix.ext
    intro i j
    exact e.map_mul x (A i j)
  have hEuler : Φ (Y.map laurentEuler) = (Φ Y).map laurentEuler := by
    apply Matrix.ext
    intro i j
    exact laurentSeriesMap_euler f (Y i j)
  have hC : Φ ((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      (HahnSeries.C : L →+* L⸨X⸩).mapMatrix (f.mapMatrix M) := by
    apply Matrix.ext
    intro i j
    exact laurentSeriesMap_C f (M i j)
  have hU : Φ ((algebraMap K[X] K⸨X⸩).mapMatrix U) =
      (algebraMap L[X] L⸨X⸩).mapMatrix ((Polynomial.mapRingHom f).mapMatrix U) := by
    apply Matrix.ext
    intro i j
    exact laurentSeriesMap_polynomial f (U i j)
  have hT : e (algebraMap K[X] K⸨X⸩ T) = algebraMap L[X] L⸨X⸩ (T.map f) :=
    laurentSeriesMap_polynomial f T
  have hm : e (single m (1 : K)) = single m (1 : L) := by simp [e]
  have h := congrArg Φ hY
  rw [hSmul, hSmul, hT, hm, map_add, map_mul, map_mul, hEuler, hC, hU] at h
  exact h

/-- A split characteristic polynomial remains split after coefficient transport. -/
theorem charpoly_map_splits (f : K →+* L) (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) :
    (f.mapMatrix M).charpoly.Splits (RingHom.id L) := by
  change (M.map f).charpoly.Splits (RingHom.id L)
  rw [Matrix.charpoly_map, Polynomial.splits_id_iff_splits]
  exact Polynomial.splits_of_splits_id f hSplit

/-- Each transported residue root comes from a root of the original split
characteristic polynomial. -/
theorem exists_charpoly_root_of_mem_map (f : K →+* L) (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) {b : L}
    (hb : b ∈ (f.mapMatrix M).charpoly.roots) :
    ∃ a ∈ M.charpoly.roots, f a = b := by
  change b ∈ (M.map f).charpoly.roots at hb
  rw [Matrix.charpoly_map, Polynomial.roots_map f hSplit] at hb
  exact Multiset.mem_map.mp hb

end Matrix

end EValuesFactorization
