import EValuesFactorization.NumberFieldGalochkinDefectBudget
import EValuesFactorization.NumberFieldLaurentRadiusComparison

/-! The converse arithmetic bound for a Laurent reduction with Galochkin denominators. -/

noncomputable section

open HahnSeries Filter NumberField Polynomial StrictEUnit
open scoped Asymptotics Classical LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- Galochkin denominators bound the ordinary radii of the original Laurent
frame and its inverse. The reduction and the denominator hypothesis use
the same connection and clearing. -/
theorem numberFieldLaurentOrdinaryDefectBudget_of_galochkin
    (T : K[X]) (hT₀ : T.coeff 0 ≠ 0) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) K[X])
    (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩)ˣ)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (hY : let Y₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) K⸨X⸩ := Y
      algebraMap K[X] K⸨X⸩ T • (Y₀.map laurentEuler + Y₀ * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
        single (1 : ℤ) (1 : K) • ((algebraMap K[X] K⸨X⸩).mapMatrix U * Y₀))
    (hSplit : M.charpoly.Splits (RingHom.id K))
    (hRat : ∀ a ∈ M.charpoly.roots, ∃ q : ℚ, (q : K) = a)
    (D : ℕ → ℕ) (hD : ∀ n, 0 < D n)
    (hIntegral : ∀ N n, n ≤ N → ∀ i j k, IsIntegral ℤ
      ((D N : K) * (dividedPolynomialConnectionSequence T U n i j).coeff k)) :
    let budget (N : ℕ) := ∑ v ∈ finitePlacesUpTo (numberFieldPrimeFiber K) N,
      numberFieldLaurentOrdinaryDefect Y v
    ((∃ B : ℝ, 1 ≤ B ∧ ∀ n, (D n : ℝ) ≤ B ^ (n + 1)) → ∃ B, ∀ n, budget n ≤ B) ∧
      (((fun n => Real.log (D n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) →
        budget =o[atTop] fun n => Real.log (n : ℝ)) := by
  classical
  let family (ij : Fin (d + 1) × Fin (d + 1)) := (U ij.1 ij.2).natDegree
  let degree := max T.natDegree ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).sup family)
  have hDeg (i j : Fin (d + 1)) : (U i j).natDegree ≤ degree :=
    (Finset.le_sup (f := family) (Finset.mem_univ (i, j))).trans (le_max_right _ _)
  obtain ⟨bad, hCompare⟩ := exists_finitePlace_laurent_radius_comparison T hT₀ U degree
    (le_max_left _ _) hDeg Y M hY hSplit hRat
  have hT : T ≠ 0 := fun h => hT₀ (by simp [h])
  have hGeneric := numberFieldConnectionDefectBudget_of_galochkin T hT U D hD hIntegral
  let rankBound : ℝ := ((d + 1) * ((d + 1) * (d + 1)) : ℕ)
  have hRankBound : 0 ≤ rankBound := Nat.cast_nonneg _
  have hLocal (v : FinitePlace K) (hv : v ∉ bad) : numberFieldLaurentOrdinaryDefect Y v ≤
      rankBound * numberFieldConnectionDefect T U v := (hCompare v hv).2.2.1
  let places := finitePlacesUpTo (numberFieldPrimeFiber K)
  exact ⟨fun h => bounded_defectBudget_of_comparison bad (numberFieldConnectionDefect T U)
      (numberFieldLaurentOrdinaryDefect Y) rankBound hRankBound
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hLocal places (hGeneric.1 h),
    fun h => littleO_defectBudget_of_comparison bad (numberFieldConnectionDefect T U)
      (numberFieldLaurentOrdinaryDefect Y) rankBound hRankBound
      (fun _ => radiusDefect_nonneg 1 _) (fun _ => radiusDefect_nonneg 1 _) hLocal places (hGeneric.2 h)⟩

end EValuesFactorization
