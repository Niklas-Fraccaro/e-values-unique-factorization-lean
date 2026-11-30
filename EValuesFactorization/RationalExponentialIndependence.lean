import Stage14LaurentPolynomialODEClosure
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Rational differential eigenvalues and the function-field step of Lemma 16. -/

namespace EValuesFactorization

open StrictEUnit Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

/-- A nonzero rational function cannot have a nonzero constant logarithmic derivative. -/
theorem rationalDerivative_ne_constant_mul {a : RatFunc k} (ha : a ≠ 0)
    {c : k} (hc : c ≠ 0) :
    stage14_rationalOrdinaryDerivation a ≠ algebraMap k (RatFunc k) c * a := by
  intro h
  let p := a.num
  let q := a.denom
  let e := algebraMap (Polynomial k) (RatFunc k)
  have hp : p ≠ 0 := RatFunc.num_eq_zero_iff.not.mpr ha
  have hq : q ≠ 0 := RatFunc.denom_ne_zero a
  have hq' : e q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hab : e p / e q = a := RatFunc.num_div_denom a
  have hfrac := h
  rw [← hab, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    stage14_rationalOrdinaryDerivation_polynomial,
    stage14_rationalOrdinaryDerivation_polynomial, inv_pow, ← div_eq_inv_mul,
    div_eq_iff (pow_ne_zero 2 hq')] at hfrac
  have hclear : e q * e p.derivative - e p * e q.derivative =
      algebraMap k (RatFunc k) c * (e p * e q) := by
    calc
      e q * e p.derivative - e p * e q.derivative =
          algebraMap k (RatFunc k) c * (e p / e q) * e q ^ 2 := hfrac
      _ = _ := by
        field_simp [hq']
        ring
  have hpoly : p.derivative * q - p * q.derivative = C c * (p * q) := by
    apply RatFunc.algebraMap_injective k
    change e (p.derivative * q - p * q.derivative) = e (C c * (p * q))
    have hC : e (C c) = algebraMap k (RatFunc k) c :=
      (IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) c).symm
    simpa only [map_sub, map_mul, hC, mul_comm (e p.derivative) (e q)] using hclear
  have hdeg₁ : (p.derivative * q).degree < (p * q).degree := by
    simpa only [Polynomial.degree_mul] using
      WithBot.add_lt_add_right (Polynomial.degree_ne_bot.mpr hq) (Polynomial.degree_derivative_lt hp)
  have hdeg₂ : (p * q.derivative).degree < (p * q).degree := by
    simpa only [Polynomial.degree_mul] using
      WithBot.add_lt_add_left (Polynomial.degree_ne_bot.mpr hp) (Polynomial.degree_derivative_lt hq)
  have hdeg := (Polynomial.degree_sub_le (p.derivative * q) (p * q.derivative)).trans_lt
    (max_lt hdeg₁ hdeg₂)
  rw [hpoly, Polynomial.degree_C_mul hc] at hdeg
  exact (lt_irrefl _) hdeg

section DifferentialExtension

variable {L : Type*} [Field L] [Algebra k L] [Algebra (RatFunc k) L]
  [IsScalarTower k (RatFunc k) L]
variable (D : Derivation k L L)
variable (hD : ∀ a : RatFunc k,
  D (algebraMap (RatFunc k) L a) =
    algebraMap (RatFunc k) L (stage14_rationalOrdinaryDerivation a))

include hD

private theorem rationalDerivative_smul_phase {v : L} {c : k}
    (hv : D v = algebraMap k L c * v) (a : RatFunc k) :
    D (a • v) = (stage14_rationalOrdinaryDerivation a + algebraMap k (RatFunc k) c * a) • v := by
  simp only [Algebra.smul_def]
  rw [D.leibniz, hD, hv]
  simp only [smul_eq_mul, map_add, map_mul, ← IsScalarTower.algebraMap_apply k (RatFunc k) L]
  ring

/-- Nonzero solutions with distinct constant exponential phases are linearly independent
over the actual rational-function field. -/
theorem linearIndependent_of_rationalDifferentialPhases {ι : Type*}
    (phase : ι → k) (hphase : Function.Injective phase)
    (v : ι → L) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i, D (v i) = algebraMap k L (phase i) * v i) :
    LinearIndependent (RatFunc k) v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro c hc i hi
    by_cases hca : c a = 0
    · have hs : ∑ j ∈ s, c j • v j = 0 := by
        simpa only [Finset.sum_insert ha, hca, zero_smul, zero_add] using hc
      exact (Finset.mem_insert.mp hi).elim (fun hh => hh.symm ▸ hca) (ih c hs i)
    · let b (j : ι) := (c a)⁻¹ * c j
      let d (j : ι) := stage14_rationalOrdinaryDerivation (b j) +
        algebraMap k (RatFunc k) (phase j) * b j
      let r (j : ι) := d j - algebraMap k (RatFunc k) (phase a) * b j
      have hb : ∑ j ∈ insert a s, b j • v j = 0 := by
        simp only [b, mul_smul, ← Finset.smul_sum, hc, smul_zero]
      have hba : b a = 1 := inv_mul_cancel₀ hca
      have hdiff (j : ι) : D (b j • v j) = d j • v j :=
        rationalDerivative_smul_phase D hD (he j) (b j)
      have hd : ∑ j ∈ insert a s, d j • v j = 0 := by
        simpa only [map_sum, map_zero, hdiff] using
          congrArg (fun x : L => D x) hb
      have hr : ∑ j ∈ insert a s, r j • v j = 0 := by
        simp only [r, sub_smul, mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, hd, hb, smul_zero, sub_zero]
      have hra : r a = 0 := by
        simp [r, d, hba]
      have hrs : ∑ j ∈ s, r j • v j = 0 := by
        simpa only [Finset.sum_insert ha, hra, zero_smul, zero_add] using hr
      have hczero (j : ι) (hj : j ∈ s) : c j = 0 := by
        have hdiff : phase a - phase j ≠ 0 :=
          sub_ne_zero.mpr fun h => ha ((hphase h).symm ▸ hj)
        have hEq : stage14_rationalOrdinaryDerivation (b j) =
            algebraMap k (RatFunc k) (phase a - phase j) * b j := by
          have hj' : r j = 0 := ih r hrs j hj
          have heq := eq_sub_of_add_eq (sub_eq_zero.mp hj')
          simpa only [map_sub, sub_mul] using heq
        have hbzero : b j = 0 :=
          not_not.mp fun hn => rationalDerivative_ne_constant_mul hn hdiff hEq
        exact (mul_eq_zero.mp hbzero).resolve_left (inv_ne_zero hca)
      have han : c a • v a = 0 := by
        rwa [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [hczero j hj, zero_smul]),
          add_zero] at hc
      exact False.elim ((smul_ne_zero hca (hv a)) han)

end DifferentialExtension


section FormalExponentials

variable [CharZero k]

private def formalExponentialPowerSeries (c : k) : PowerSeries k :=
  PowerSeries.mk fun n => c ^ n / (n.factorial : k)

/-- The exponential of a constant phase, viewed as a formal Laurent series at zero. -/
noncomputable def formalLaurentExponential (c : k) : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (formalExponentialPowerSeries c)

theorem formalLaurentExponential_ne_zero (c : k) : formalLaurentExponential c ≠ 0 := by
  have h₀ : (formalLaurentExponential c).coeff 0 = 1 := by
    change (HahnSeries.ofPowerSeries ℤ k (formalExponentialPowerSeries c)).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    simp [formalExponentialPowerSeries]
  intro h
  simp [h] at h₀

/-- The ordinary Laurent derivative has the stated exponential phase. -/
theorem formalLaurentExponential_derivative (c : k) :
    laurentOrdinaryDerivation (formalLaurentExponential c) =
      algebraMap k (LaurentSeries k) c * formalLaurentExponential c := by
  have h : PowerSeries.derivative k (formalExponentialPowerSeries c) =
      PowerSeries.C k c * formalExponentialPowerSeries c := by
    ext n
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
      formalExponentialPowerSeries, PowerSeries.coeff_mk, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hn : (↑n + 1 : k) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hf : (↑n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn, hf]
    ring
  unfold formalLaurentExponential
  rw [laurentOrdinaryDerivation_ofPowerSeries, h, map_mul, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

set_option maxHeartbeats 600000 in
/-- Distinct formal exponential phases are linearly independent over rational functions. -/
theorem linearIndependent_formalLaurentExponentials :
    LinearIndependent (RatFunc k) (formalLaurentExponential (k := k)) := by
  letI : SMul k (LaurentSeries k) := Algebra.toSMul
  letI : SMul k (RatFunc k) := Algebra.toSMul
  letI : Module k (LaurentSeries k) := Algebra.toModule
  letI : Module k (RatFunc k) := Algebra.toModule
  letI : IsScalarTower k (RatFunc k) (LaurentSeries k) := stage14_rationalLaurentScalarTower
  refine linearIndependent_of_rationalDifferentialPhases (L := LaurentSeries k)
    stage14_laurentAlgebraDerivation ?_ id Function.injective_id
    formalLaurentExponential formalLaurentExponential_ne_zero ?_
  · intro a
    rw [stage14_laurentAlgebraDerivation_apply, stage14_rationalLaurent_differential]
  · intro c
    rw [stage14_laurentAlgebraDerivation_apply]
    exact formalLaurentExponential_derivative c

end FormalExponentials

end EValuesFactorization
