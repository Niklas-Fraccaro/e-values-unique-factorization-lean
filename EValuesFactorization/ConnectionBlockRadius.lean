import EValuesFactorization.PadicFactorialRate
import Mathlib.Analysis.Normed.Group.Basic

/-! A bound on a single iterate controls the radius of a divided connection orbit. -/

noncomputable section

open scoped NNReal ENNReal

namespace EValuesFactorization

variable {F V : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V]

private theorem nnnorm_iterate_mul_le (D : V → V) (N : ℕ) {B : ℝ≥0}
    (hD : ∀ x, ‖D^[N] x‖₊ ≤ B * ‖x‖₊) (k : ℕ) (x : V) :
    ‖D^[N * k] x‖₊ ≤ B ^ k * ‖x‖₊ := by
  rw [Function.iterate_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (hD _).trans ((mul_le_mul_left' ih B).trans_eq (mul_assoc _ _ _).symm)

/-- A submultiplicative estimate on one positive iterate gives a lower
bound for each scalar component of the divided connection orbit. -/
theorem le_radius_dividedConnectionOrbit_of_block (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (D : V → V) {N : ℕ} (hN : 0 < N) {B : ℝ≥0} (hB : 0 < B)
    (hD : ∀ x, ‖D^[N] x‖₊ ≤ B * ‖x‖₊) (a : V → F) (ha : ∀ x, ‖a x‖₊ ≤ ‖x‖₊) (v : V) :
    ((padicFactorialRadius p * (B ^ (1 / (N : ℝ)))⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars F fun n => a (D^[n] v) / (n.factorial : F)).radius := by
  let q : ℝ≥0 := B ^ (1 / (N : ℝ))
  have hPow : q ^ N = B := by
    have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    change (B ^ (1 / (N : ℝ))) ^ N = B
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hNreal, NNReal.rpow_one]
  rw [radius_factorial_normalization_padic p F, ENNReal.coe_mul]
  apply mul_le_mul_left'
  let C := (Finset.univ : Finset (Fin N)).sup (fun j => ‖D^[j.val] v‖₊ * (q⁻¹) ^ j.val)
  apply (FormalMultilinearSeries.ofScalars F fun n => a (D^[n] v)).le_radius_of_bound_nnreal C
  intro n
  have hScalar : ‖FormalMultilinearSeries.ofScalars F (fun m => a (D^[m] v)) n‖₊ =
      ‖a (D^[n] v)‖₊ := NNReal.coe_injective (FormalMultilinearSeries.ofScalars_norm F _ n)
  rw [hScalar]
  let k := n / N
  let j := n % N
  have hj : j < N := Nat.mod_lt _ hN
  have hn : n = N * k + j := by
    simpa only [k, j, add_comm] using (Nat.mod_add_div n N).symm
  have hEntry : ‖D^[n] v‖₊ ≤ B ^ k * ‖D^[j] v‖₊ := by
    rw [hn, Function.iterate_add_apply]
    exact nnnorm_iterate_mul_le D N hD k _
  calc
    _ ≤ (B ^ k * ‖D^[j] v‖₊) * (q⁻¹) ^ n :=
      mul_le_mul_right' ((ha _).trans hEntry) _
    _ = ‖D^[j] v‖₊ * (q⁻¹) ^ j := by
      calc
        _ = (B ^ k * (q⁻¹) ^ (N * k)) * (‖D^[j] v‖₊ * (q⁻¹) ^ j) := by
          rw [hn, pow_add]
          ac_rfl
        _ = _ := by
          rw [pow_mul, inv_pow, hPow, ← mul_pow, mul_inv_cancel₀ hB.ne', one_pow, one_mul]
    _ ≤ C := Finset.le_sup (f := fun u : Fin N => ‖D^[u.val] v‖₊ * (q⁻¹) ^ u.val)
      (Finset.mem_univ (⟨j, hj⟩ : Fin N))

end EValuesFactorization
