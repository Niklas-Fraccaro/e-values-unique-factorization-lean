import WideE.Conjugates
import WideE.LaurentExistence
import StrictEDivisionCoefficients

/-! Division by the fiber parameter in the strict class, allowing arbitrary
algebraic coefficients. Conjugation preserves the Taylor-series identity
given by the verified division in the wide class. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit

local notation "k₀" => WideE.AlgebraicComplex
local notation "A₀" => subfieldEntireFunctionAlgebra algebraicSubfield

local instance strictDivisionEntireRing : CommRing A₀ :=
  (subfieldEntireFunctionAlgebra algebraicSubfield).toCommRing

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
private theorem formal_coordinate_sub_one {f g : ℂ → ℂ} {a b : ℕ → k₀}
    (hdf : Differentiable ℂ f) (hdg : Differentiable ℂ g)
    (ha : HasFactorialExpansion f a) (hb : HasFactorialExpansion g b)
    (h : ∀ z, (z - 1) * g z = f z) :
    (PowerSeries.X - 1) * stage41_strictFormalSeries b = stage41_strictFormalSeries a := by
  let F := taylorRealization f hdf ha
  let G := taylorRealization g hdg hb
  have he : (subfieldEntireCoordinate algebraicSubfield - 1) * G = F := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change (z - 1) * g z = f z
    exact h z
  have ht := congrArg (subfieldEntireTaylorAlgHom algebraicSubfield) he
  simpa only [F, G, map_sub, map_one, map_mul, subfieldEntireTaylorAlgHom_coordinate,
    taylorRealization_factorialSeries] using ht

private theorem divisionCoeff_of_formal_coordinate_sub_one {a b : ℕ → k₀}
    (h : (PowerSeries.X - 1) * stage41_strictFormalSeries b = stage41_strictFormalSeries a) :
    b = strictEDivisionCoeff a := by
  funext n
  induction n with
  | zero =>
    have hx : PowerSeries.coeff k₀ 0 (PowerSeries.X * stage41_strictFormalSeries b) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    have he := congrArg (PowerSeries.coeff k₀ 0) h
    simp only [sub_mul, one_mul, map_sub, hx, stage41_coeff_strictFormalSeries,
      Nat.factorial_zero, Nat.cast_one, div_one, zero_sub] at he
    simpa only [strictEDivisionCoeff, neg_neg] using congrArg Neg.neg he
  | succ n ih =>
    have he := congrArg (PowerSeries.coeff k₀ (n + 1)) h
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      stage41_coeff_strictFormalSeries] at he
    have hn : (n + 1 : k₀) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hf : (n.factorial : k₀) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnf : ((n + 1).factorial : k₀) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hshift : b n / (n.factorial : k₀) = ((n + 1 : k₀) * b n) / ((n + 1).factorial : k₀) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp [hn, hf]
      ring
    rw [hshift, ← sub_div] at he
    have hh := (div_left_inj' hnf).mp he
    rw [strictEDivisionCoeff, ← ih]
    linear_combination -hh

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
private theorem conjugate_zeros_of_formal_coordinate_sub_one {a b : ℕ → k₀}
    (ha : HasWideEArithmetic a) (hb : HasWideEArithmetic b)
    (h : (PowerSeries.X - 1) * stage41_strictFormalSeries b = stage41_strictFormalSeries a)
    (σ : k₀ →ₐ[ℚ] ℂ) :
    HasSum (fun n => σ (a n) / (n.factorial : ℂ)) 0 := by
  let τ : k₀ →ₐ[ℚ] k₀ := σ.codRestrict (algebraicClosure ℚ ℂ).toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom σ)
  let F := wideSeriesRealization (fun n => τ (a n)) (ha.map τ)
  let G := wideSeriesRealization (fun n => τ (b n)) (hb.map τ)
  have hm := congrArg (PowerSeries.map τ.toRingHom) h
  have hrel : (subfieldEntireCoordinate algebraicSubfield - 1) * G = F := by
    apply subfieldEntireTaylorAlgHom_injective algebraicSubfield
    simp only [map_mul, map_sub, map_one, subfieldEntireTaylorAlgHom_coordinate,
      F, G, wideSeriesRealization_taylor]
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, stage41_strictFormalSeries_map] using hm
  have he := congrArg (fun u : A₀ => u.val.val 1) hrel
  change (1 - 1 : ℂ) * G.val.val 1 = F.val.val 1 at he
  rw [sub_self, zero_mul] at he
  have hs := (ha.map τ).expansion 1
  change HasSum (fun n => σ (a n) * (1 : ℂ) ^ n / (n.factorial : ℂ)) (F.val.val 1) at hs
  rw [← he] at hs
  simpa only [one_pow, mul_one] using hs

/-- For algebraic factorial coefficients the original denominators suffice, and
the strict conjugate bounds follow from the vanishing of every conjugate series. -/
theorem strictEArithmetic_divisionCoeff_of_conjugate_zeros (a : ℕ → k₀)
    (ha : HasStrictEArithmetic a)
    (hzero : ∀ σ : k₀ →ₐ[ℚ] ℂ, HasSum (fun n => σ (a n) / (n.factorial : ℂ)) 0) :
    HasStrictEArithmetic (strictEDivisionCoeff a) := by
  obtain ⟨C, hC, hc, d, hd, hdb, hint⟩ := ha
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCC : C ≤ C ^ 2 * Real.exp C := by
    calc
      C ≤ C ^ 2 := by nlinarith
      _ ≤ C ^ 2 * Real.exp C := le_mul_of_one_le_right (sq_nonneg C) (Real.one_le_exp hC0)
  refine ⟨C ^ 2 * Real.exp C, hC.trans hCC, ?_, d, hd,
    fun n => (hdb n).trans (pow_le_pow_left₀ hC0 hCC _), ?_⟩
  · intro σ n
    change ‖σ.toRingHom (strictEDivisionCoeff a n)‖ ≤ _
    rw [map_strictEDivisionCoeff]
    exact strictEDivisionCoeff_geometric_bound (fun n => σ (a n)) C hC (hc σ) (hzero σ) n
  · intro n j
    let e := (algebraicClosure ℚ ℂ).val.toRingHom
    change j ≤ n → IsIntegral ℤ ((d n : ℂ) * e (strictEDivisionCoeff a j))
    rw [map_strictEDivisionCoeff]
    induction j with
    | zero =>
      intro h
      simpa only [strictEDivisionCoeff, mul_neg] using (hint n 0 h).neg
    | succ j ih =>
      intro h
      have hnat : IsIntegral ℤ (j + 1 : ℂ) := by
        simpa only [Nat.cast_succ] using strictE_natCast_isIntegral (j + 1)
      rw [strictEDivisionCoeff, mul_sub, ← mul_assoc, mul_comm (d n : ℂ) (j + 1 : ℂ), mul_assoc]
      exact (hnat.mul (ih (Nat.le_trans (Nat.le_succ j) h))).sub (hint n (j + 1) h)

/-- Division by z - 1 preserves strict E-functions, including arbitrary algebraic
factorial coefficients. -/
theorem strictEFunction_divAtOne {f : ℂ → ℂ} (hf : IsStrictEFunction f) (hz : f 1 = 0) :
    ∃ g : ℂ → ℂ, IsStrictEFunction g ∧ ∀ z, (z - 1) * g z = f z := by
  obtain ⟨g, hg, h⟩ := wideEFunction_divAtOne (isWideEFunction_of_strict hf) hz
  obtain ⟨a, hdf, ha, _, haa⟩ := hf
  obtain ⟨b, hdg, hb, hODE, hba, _⟩ := hg
  have hp := formal_coordinate_sub_one hdf hdg ha hb h
  have hzero := conjugate_zeros_of_formal_coordinate_sub_one (hasWideEArithmetic_of_strict haa) hba hp
  have hs : HasStrictEArithmetic b := by
    rw [divisionCoeff_of_formal_coordinate_sub_one hp]
    exact strictEArithmetic_divisionCoeff_of_conjugate_zeros a haa hzero
  exact ⟨g, ⟨b, hdg, hb, hODE, hs⟩, h⟩

end

end EValuesFactorization
