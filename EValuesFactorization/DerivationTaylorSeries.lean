import FocusedFourierNormalizationCore
import Mathlib.RingTheory.PowerSeries.Derivative

/-! The factorial-normalized Taylor map attached to a derivation on a
field of characteristic zero. -/

noncomputable section

open scoped PowerSeries
open StrictEUnit

namespace EValuesFactorization

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero F]

/-- The formal Taylor map of a field derivation. Multiplicativity is the
binomial Leibniz rule divided by the factorial. -/
def derivationTaylorSeries (D : Derivation k F F) : F →+* F⟦X⟧ where
  toFun a := PowerSeries.mk fun n => (D : F → F)^[n] a / (n.factorial : F)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    simp [iterate_map_zero]
  map_one' := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [PowerSeries.coeff_one]
    | succ n =>
      simp [PowerSeries.coeff_one, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero]
  map_add' a b := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, map_add, iterate_map_add, add_div]
  map_mul' a b := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      mul_comm a b, logFourier_iterate_leibniz D, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [PowerSeries.coeff_mk, nsmul_eq_mul]
    have hF (j : ℕ) : (j.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hN : (n.choose i : F) * (i.factorial : F) * ((n - i).factorial : F) = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    apply (div_eq_iff (hF n)).mpr
    rw [← hN]
    field_simp [hF i, hF (n - i)]
    ring

@[simp] theorem coeff_derivationTaylorSeries (D : Derivation k F F) (a : F) (n : ℕ) :
    PowerSeries.coeff F n (derivationTaylorSeries D a) = (D : F → F)^[n] a / (n.factorial : F) := by
  exact PowerSeries.coeff_mk (R := F) n (fun n => (D : F → F)^[n] a / (n.factorial : F))

@[simp] theorem constantCoeff_derivationTaylorSeries (D : Derivation k F F) (a : F) :
    PowerSeries.constantCoeff F (derivationTaylorSeries D a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_derivationTaylorSeries]
  simp

/-- The Taylor map carries the input derivation to the formal derivative in
the Taylor variable. -/
theorem derivative_derivationTaylorSeries (D : Derivation k F F) (a : F) :
    PowerSeries.derivative F (derivationTaylorSeries D a) = derivationTaylorSeries D (D a) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, coeff_derivationTaylorSeries, coeff_derivationTaylorSeries,
    ← Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hF : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn : (n : F) + 1 ≠ 0 := by
    simpa only [Nat.cast_succ] using (Nat.cast_ne_zero.mpr n.succ_ne_zero : (n.succ : F) ≠ 0)
  field_simp [hF, hn]
  exact mul_assoc _ _ _

end EValuesFactorization
