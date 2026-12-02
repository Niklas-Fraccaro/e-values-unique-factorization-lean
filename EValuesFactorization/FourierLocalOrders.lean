import EValuesFactorization.LaurentLeadingCoefficient
import LaurentEulerDerivation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The Fourier relation has exact Laurent orders in its two formal normal forms. -/

noncomputable section

open HahnSeries StrictEUnit Finset
open scoped LaurentSeries Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Every finite vector of Laurent series has a common lower bound on its support. -/
theorem exists_laurentVector_coeff_lower_bound (f : ι → K⸨X⸩) :
    ∃ a : ℤ, ∀ n < a, (fun i => (f i).coeff n) = (0 : ι → K) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, fun _ _ => funext (fun i => (h.false i).elim)⟩
  | inr h =>
    letI : Nonempty ι := h
    have hl (i : ι) : ∃ a : ℤ, ∀ n < a, (f i).coeff n = 0 := by
      refine ⟨(f i).order, fun n hn => ?_⟩
      by_contra hne
      exact (not_le_of_gt hn) (order_le_of_coeff_ne_zero hne)
    choose a ha using hl
    refine ⟨Finset.univ.inf' Finset.univ_nonempty a, ?_⟩
    intro n hn
    ext i
    exact ha i n (hn.trans_le (Finset.inf'_le a (Finset.mem_univ i)))

private theorem coeff_mul_eq_zero_of_positive_left
    (u f : K⸨X⸩) {n : ℤ} (hu : ∀ a ≤ 0, u.coeff a = 0)
    (hf : ∀ b < n, f.coeff b = 0) : (u * f).coeff n = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  have h := mem_addAntidiagonal.mp hab
  by_cases ha : ab.1 ≤ 0
  · rw [hu _ ha, zero_mul]
  · rw [hf _ (by omega : ab.2 < n), mul_zero]

private theorem coeff_constant_mulVec [DecidableEq ι] (M : Matrix ι ι K) (f : ι → K⸨X⸩)
    (n : ℤ) (i : ι) :
    ((((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) *ᵥ f) i).coeff n =
      (M *ᵥ fun j => (f j).coeff n) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, coeff_sum,
    HahnSeries.C_apply]
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => arg 2; rw [← add_zero n]
  rw [coeff_single_mul_add]

/-- At the origin, the operator `z⁻¹(θ+M)+ξ` lowers the support bound
exactly by one when every integral shift of the residue is invertible. -/
theorem fourierOrigin_coeff_vanish_iff [DecidableEq ι]
    (M : Matrix ι ι K) (ξ : K) (f g : ι → K⸨X⸩) (b : ℤ)
    (hM : ∀ n : ℤ, Function.Injective fun v : ι → K => (n : K) • v + M *ᵥ v)
    (hg : ∀ i, g i = single (-1 : ℤ) (1 : K) *
      (laurentEuler (f i) + (((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) *ᵥ f) i) + ξ • f i) :
    (∀ n < b - 1, ∀ i, (g i).coeff n = 0) ↔ (∀ n < b, ∀ i, (f i).coeff n = 0) := by
  obtain ⟨a, ha⟩ := exists_laurentVector_coeff_lower_bound f
  let F (n : ℤ) (i : ι) := (f i).coeff n
  let G (n : ℤ) (i : ι) := (g i).coeff (n - 1)
  let D (n : ℤ) (v : ι → K) := (n : K) • v + M *ᵥ v
  have hLeading (n : ℤ) (hn : ∀ m < n, F m = 0) : G n = D n (F n) := by
    ext i
    have hfi : (f i).coeff (n - 1) = 0 := congrFun (hn _ (by omega)) i
    simp only [G, D, F, hg, coeff_add, coeff_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hfi, mul_zero, add_zero]
    rw [sub_eq_add_neg, coeff_single_mul_add, one_mul, coeff_add,
      laurentEuler_coeff, coeff_constant_mulVec]
  have hD (n : ℤ) : D n 0 = 0 := by simp [D]
  rw [show (∀ n < b - 1, ∀ i, (g i).coeff n = 0) ↔ (∀ n < b, G n = 0) from by
    constructor
    · intro h n hn
      ext i
      exact h (n - 1) (by omega) i
    · intro h n hn i
      have he := congrFun (h (n + 1) (by omega)) i
      simpa only [G, add_sub_cancel_right] using he]
  rw [forall_lt_eq_zero_iff_of_injective_leading_term F G D ha hM hD hLeading]
  exact ⟨fun h n hn i => congrFun (h n hn) i, fun h n hn => funext (h n hn)⟩

/-- At infinity the derivative is `-w θ`, so its contribution and the
positive-order remainder leave the invertible constant term as leading map. -/
theorem fourierInfinity_coeff_vanish_iff [DecidableEq ι]
    (M : Matrix ι ι K) (R : Matrix ι ι K⸨X⸩) (f g : ι → K⸨X⸩) (b : ℤ)
    (hM : Function.Injective (M.mulVec : (ι → K) → (ι → K)))
    (hR : ∀ i j n, n ≤ 0 → (R i j).coeff n = 0)
    (hg : ∀ i, g i = -(single (1 : ℤ) (1 : K) * laurentEuler (f i)) +
      (((HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) *ᵥ f) i + (R *ᵥ f) i) :
    (∀ n < b, ∀ i, (g i).coeff n = 0) ↔ (∀ n < b, ∀ i, (f i).coeff n = 0) := by
  obtain ⟨a, ha⟩ := exists_laurentVector_coeff_lower_bound f
  let F (n : ℤ) (i : ι) := (f i).coeff n
  let G (n : ℤ) (i : ι) := (g i).coeff n
  have hLeading (n : ℤ) (hn : ∀ m < n, F m = 0) : G n = M *ᵥ F n := by
    ext i
    have hfi (j : ι) (m : ℤ) (hm : m < n) : (f j).coeff m = 0 :=
      congrFun (hn m hm) j
    have hRf : ((R *ᵥ f) i).coeff n = 0 := by
      simp only [Matrix.mulVec, dotProduct, coeff_sum]
      apply Finset.sum_eq_zero
      intro j hj
      exact coeff_mul_eq_zero_of_positive_left _ _ (hR i j) (hfi j)
    have hDf : (single (1 : ℤ) (1 : K) * laurentEuler (f i)).coeff n = 0 := by
      exact coeff_mul_eq_zero_of_positive_left _ _
        (fun m hm => coeff_single_of_ne (by omega))
        (fun m hm => by rw [laurentEuler_coeff, hfi i m hm, mul_zero])
    simp only [G, F, hg, coeff_add, coeff_neg, hDf, neg_zero, hRf, zero_add, add_zero,
      coeff_constant_mulVec]
  have hLeadingIff := forall_lt_eq_zero_iff_of_injective_leading_term F G (fun _ => M.mulVec)
    ha (fun _ => hM) (fun _ => Matrix.mulVec_zero _) hLeading (b := b)
  exact ⟨fun h n hn i => congrFun (hLeadingIff.mp (fun m hm => funext (h m hm)) n hn) i,
    fun h n hn i => congrFun (hLeadingIff.mpr (fun m hm => funext (h m hm)) n hn) i⟩

end EValuesFactorization
