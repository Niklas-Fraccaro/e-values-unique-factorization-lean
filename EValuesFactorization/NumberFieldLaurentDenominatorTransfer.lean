import EValuesFactorization.NumberFieldLaurentExceptional
import EValuesFactorization.NumberFieldLaurentLargePrime

/-! Global denominator growth from the effective good-place estimate. -/

noncomputable section

open HahnSeries NumberField Filter Polynomial StrictEUnit Finset
open scoped LaurentSeries PowerSeries Asymptotics Classical

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

set_option maxHeartbeats 1400000 in
/-- The effective local coefficient estimate up to the affine prime cutoff
gives common denominators for the original Laurent matrix and inverse.
Large primes, exceptional places, and the change to the generic budget
follow from the regular-singular system itself. -/
theorem numberField_laurent_denominators_of_effective_local_estimate
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (D : ℕ) (hTDegree : (T * X).natDegree ≤ D) (hUDegree : ∀ i j, (U i j).natDegree ≤ D)
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        (algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀)
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (hLocal : ∀ (s : ℤ) (A : ℕ), 0 < A → ∃ (bad : Finset (FinitePlace K)) (γ κ : ℝ),
      0 ≤ γ ∧ 0 ≤ κ ∧ ∀ n v, v ∉ bad → finitePlaceRationalPrime v ≤ A * (n + 1) →
        ∀ m ≤ n, ∀ u, ‖laurentUnitCoeff (finitePlaceLaurentUnit v Y) s m u‖ ≤
          Real.exp (γ * (n + 1 : ℝ) * numberFieldLaurentOrdinaryDefect Y v +
            κ * ((1 + (Nat.log (finitePlaceRationalPrime v) (A * (n + 1)) : ℝ)) *
              Real.log (finitePlaceRationalPrime v : ℝ)))) :
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) n,
      numberFieldConnectionDefect (T * X) U v
    ∃ (s : ℤ) (denom : ℕ → ℕ), (∀ n, 0 < denom n) ∧
      (∀ n m, m ≤ n → ∀ u, IsIntegral ℤ ((denom n : K) * laurentUnitCoeff Y s m u)) ∧
      ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B ^ (n + 1)) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        ((fun n => Real.log (denom n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (denom n : ℝ) ≤ B * (n.factorial : ℝ) ^ ε) := by
  obtain ⟨badCompare, hCompare⟩ :=
    exists_finitePlace_laurent_euler_radius_comparison T hT₀ U D hTDegree hUDegree Y M hY hSplit hRat
  obtain ⟨badCutoff, A, s, hA, hCutoff⟩ :=
    exists_finitePlace_laurent_largePrime_integral T U hT₀ Y M hY hSplit hRat
  obtain ⟨badLocal, γ, κ, hγ, hκ, hEstimate⟩ := hLocal s A hA
  refine ⟨s, numberField_laurent_denominator_of_local_bounds (T * X) U Y s ?_
    (badCutoff ∪ badLocal) A hA γ κ hγ hκ ?_ ?_ ?_⟩
  · refine ⟨badCompare, (((d + 1) * ((d + 1) * (d + 1)) : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
    exact fun v hv => (hCompare v hv).2.2.1
  · exact fun n v hv => hEstimate n v (fun h => hv (mem_union_right _ h))
  · exact fun n v hv => hCutoff n v (fun h => hv (mem_union_left _ h))
  · intro v _
    exact exists_finitePlace_laurent_coeff_exponential_bound Y s v
      (finitePlace_laurent_ordinaryRadius_pos_of_cleared_euler v T U hT₀ Y M hY hSplit hRat)

end EValuesFactorization
