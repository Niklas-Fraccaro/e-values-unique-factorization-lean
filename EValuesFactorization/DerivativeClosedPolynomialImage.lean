import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Adjoin.Polynomial

/-! A nonconstant algebra of one variable closed under differentiation is the whole polynomial algebra. -/

namespace EValuesFactorization

noncomputable section

open Function Polynomial
open scoped Polynomial

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- In characteristic zero, differentiation reduces a nonconstant generator
to a linear polynomial, hence the derivative-stable image contains the parameter. -/
theorem surjective_polynomialMap_of_derivative_closed (f : A →ₐ[k] k[X])
    (hClosed : ∀ p ∈ f.range, p.derivative ∈ f.range)
    {p : k[X]} (hp : p ∈ f.range) (hNonconstant : p.natDegree ≠ 0) : Surjective f := by
  have hIter (n : ℕ) : (Polynomial.derivative^[n] p) ∈ f.range := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hClosed _ ih
  let q := Polynomial.derivative^[p.natDegree - 1] p
  have hq : q ∈ f.range := hIter _
  have hDeg : q.natDegree ≤ 1 := (Polynomial.natDegree_iterate_derivative p _).trans (by omega)
  let c := q.coeff 1
  let b := q.coeff 0
  have hc : c ≠ 0 := by
    change (Polynomial.derivative^[p.natDegree - 1] p).coeff 1 ≠ 0
    rw [Polynomial.coeff_iterate_derivative, show 1 + (p.natDegree - 1) = p.natDegree by omega,
      nsmul_eq_mul, Polynomial.coeff_natDegree]
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    · exact Polynomial.leadingCoeff_ne_zero.mpr fun h => hNonconstant (by rw [h, Polynomial.natDegree_zero])
  have hLinear : q = Polynomial.C c * Polynomial.X + Polynomial.C b :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hDeg
  have hSubtract : q - Polynomial.C b = Polynomial.C c * Polynomial.X := by
    rw [hLinear, add_sub_cancel_right]
  have hX : (Polynomial.X : k[X]) ∈ f.range := by
    have h := f.range.mul_mem (f.range.algebraMap_mem c⁻¹)
      (f.range.sub_mem hq (f.range.algebraMap_mem b))
    change Polynomial.C c⁻¹ * (q - Polynomial.C b) ∈ f.range at h
    rwa [hSubtract, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h
  apply (AlgHom.range_eq_top f).mp
  apply top_unique
  rw [← Polynomial.adjoin_X]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX)

end

end EValuesFactorization
