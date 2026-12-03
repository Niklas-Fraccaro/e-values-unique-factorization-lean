import EValuesFactorization.BigCellBoundaryOpen
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.AtPrime

/-! A primitive curve identifies its simple-cell closure as part of the boundary. -/

namespace EValuesFactorization

noncomputable section

open scoped Polynomial

variable {k H D I : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [Algebra k H] [Algebra.FiniteType k H] [CommRing D]

omit [Field k] [IsAlgClosed k] [Algebra k H] [Algebra.FiniteType k H] in
/-- Polynomial order one forces the center of the actual curve to lie in
the boundary, since its chart numerator is invertible on the chart. -/
theorem mem_boundary_of_orderOne_curve (P : Ideal H) [P.IsPrime]
    (f : H →+* D[X]) (hCenter : ∀ x, x ∈ P ↔ (f x).coeff 0 = 0)
    (a b : H) (m : ℕ) (u : D) (hUnit : IsUnit (algebraMap H (Localization.Away b) a))
    (hOrder : f a = Polynomial.C u * Polynomial.X * f b ^ m) : b ∈ P := by
  have haP : a ∈ P := (hCenter a).mpr (by
    rw [Polynomial.coeff_zero_eq_eval_zero, hOrder]
    simp)
  by_contra hbP
  let g := algebraMap H (Localization.AtPrime P)
  have hb : IsUnit (g b) := (IsLocalization.AtPrime.isUnit_to_map_iff _ P b).mpr hbP
  let F : Localization.Away b →+* Localization.AtPrime P := IsLocalization.Away.lift b hb
  have ha := hUnit.map F
  rw [IsLocalization.Away.lift_eq] at ha
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P a).mp ha haP

/-- Closed-point detection by the simple cells and one primitive curve
through each simple cell identify the radical of the chart boundary. -/
theorem radical_eq_iInf_of_primitive_curve_boundary
    (b : H) (P : I → Ideal H) (hPrime : ∀ i, (P i).IsPrime)
    (hDetect : ∀ x : H, (∀ i, x ∈ P i) → ∀ p : H →ₐ[k] k, p b = 0 → p x = 0)
    (f : I → H →+* D[X]) (hCenter : ∀ i x, x ∈ P i ↔ (f i x).coeff 0 = 0)
    (a : I → H) (m : I → ℕ) (u : I → D)
    (hUnit : ∀ i, IsUnit (algebraMap H (Localization.Away b) (a i)))
    (hOrder : ∀ i, f i (a i) = Polynomial.C (u i) * Polynomial.X * f i b ^ m i) :
    (Ideal.span ({b} : Set H)).radical = ⨅ i, P i := by
  refine le_antisymm ?_ ?_
  · apply le_iInf
    intro i
    letI : (P i).IsPrime := hPrime i
    have hb : b ∈ P i :=
      mem_boundary_of_orderOne_curve (P i) (f i) (hCenter i) (a i) b (m i) (u i) (hUnit i) (hOrder i)
    exact (hPrime i).radical_le_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))
  · intro x hx
    apply mem_radical_span_of_vanishing (F := k)
    exact hDetect x (fun i => (iInf_le P i) hx)

end

end EValuesFactorization
