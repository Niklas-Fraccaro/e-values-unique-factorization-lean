import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Polynomial projectors onto the primary parts of a split matrix. -/

noncomputable section

open Function Polynomial

namespace EValuesFactorization

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Polynomial projectors for a split annihilator, obtained by lifting the
coordinate idempotents from the Chinese remainder ring. -/
theorem exists_matrixSpectralProjectors (M : Matrix ι ι K) (a : σ → K)
    (ha : Injective a) (m : σ → ℕ)
    (hM : aeval M (∏ i, (X - C (a i)) ^ m i) = 0) :
    ∃ P : σ → Matrix ι ι K, (∑ i, P i) = 1 ∧
      ∀ i, P i * P i = P i ∧ Commute (M - a i • 1) (P i) ∧
        (M - a i • 1) ^ m i * P i = 0 := by
  classical
  let f (i : σ) : K[X] := (X - C (a i)) ^ m i
  let J (i : σ) : Ideal K[X] := Ideal.span {f i}
  have hCoprime : Pairwise (IsCoprime on f) := fun i j h =>
    (Polynomial.pairwise_coprime_X_sub_C ha h).pow
  have hJ : Pairwise (IsCoprime on J) := fun i j h =>
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (hCoprime h)
  let φ : K[X] →+* (∀ i, K[X] ⧸ J i) :=
    (Ideal.quotientInfToPiQuotient J).comp (Ideal.Quotient.mk _)
  have hSurj : Surjective φ :=
    (Ideal.quotientInfToPiQuotient_surj hJ).comp Ideal.Quotient.mk_surjective
  choose e he using fun i : σ => hSurj (fun j => if i = j then 1 else 0)
  have hCoord (i : σ) (x : K[X]) : φ x i = Ideal.Quotient.mk (J i) x := rfl
  have hEval {x : K[X]} (hx : φ x = 0) : aeval M x = 0 := by
    have hdvd : (∏ i, f i) ∣ x := Fintype.prod_dvd_of_coprime hCoprime fun i =>
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
        rw [← hCoord, hx, Pi.zero_apply]))
    obtain ⟨y, rfl⟩ := hdvd
    rw [map_mul, hM, zero_mul]
  refine ⟨fun i => aeval M (e i), ?_, fun i => ?_⟩
  · have hs : φ ((∑ i, e i) - 1) = 0 := by
      rw [map_sub, map_sum, map_one, sub_eq_zero]
      funext i
      simp [Finset.sum_apply, he]
    have h := hEval hs
    rwa [map_sub, map_sum, map_one, sub_eq_zero] at h
  · have hId : φ (e i * e i - e i) = 0 := by
      rw [map_sub, map_mul, sub_eq_zero, he]
      funext j
      by_cases h : i = j <;> simp [h]
    have hProd : φ (f i * e i) = 0 := by
      rw [map_mul, he]
      funext j
      by_cases h : i = j
      · subst j
        change φ (f i) i * (if i = i then 1 else 0) = 0
        rw [if_pos rfl, mul_one, hCoord, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      · simp [h]
    have haeval : aeval M (X - C (a i)) = M - a i • 1 := by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    refine ⟨by simpa only [map_sub, map_mul, sub_eq_zero] using hEval hId, ?_, ?_⟩
    · rw [← haeval]
      exact (Commute.all _ _).map (aeval M).toRingHom
    · simpa only [map_mul, f, map_pow, haeval] using hEval hProd

/-- Simultaneous projectors for the distinct roots of the characteristic
polynomial of a split matrix. -/
theorem exists_matrixSpectralProjectors_of_splits [DecidableEq K] (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) :
    let s := M.charpoly.roots.toFinset
    ∃ P : s → Matrix ι ι K, (∑ i, P i) = 1 ∧
      ∀ i, P i * P i = P i ∧ Commute (M - (i : K) • 1) (P i) ∧
        (M - (i : K) • 1) ^ (M.charpoly.roots.count (i : K)) * P i = 0 := by
  classical
  let s := M.charpoly.roots.toFinset
  let f (x : K) : K[X] := X - C x
  have hProd : (∏ i : s, f i ^ M.charpoly.roots.count (i : K)) = M.charpoly := by
    calc
      _ = ∏ i ∈ s, f i ^ M.charpoly.roots.count i :=
        Finset.prod_coe_sort s (fun i : K => f i ^ M.charpoly.roots.count i)
      _ = (M.charpoly.roots.map f).prod := (Finset.prod_multiset_map_count _ _).symm
      _ = M.charpoly := (eq_prod_roots_of_monic_of_splits_id M.charpoly_monic hSplit).symm
  exact exists_matrixSpectralProjectors M (fun i : s => (i : K)) Subtype.val_injective
    (fun i => M.charpoly.roots.count (i : K)) (by rw [hProd]; exact M.aeval_self_charpoly)

end EValuesFactorization
