import EValuesFactorization.RationalExponentialIndependence
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! The algebraic independence of formal exponentials in Lemma 16. -/

namespace EValuesFactorization

open scoped BigOperators

variable {k : Type*} [Field k] [CharZero k]

/-- The factorial-coefficient exponential agrees with the scaled Mathlib exponential. -/
theorem formalLaurentExponential_eq_rescale_exp (c : k) :
    formalLaurentExponential c =
      HahnSeries.ofPowerSeries ℤ k (PowerSeries.rescale c (PowerSeries.exp k)) := by
  have h : (PowerSeries.mk fun n => c ^ n / (n.factorial : k)) =
      PowerSeries.rescale c (PowerSeries.exp k) := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_mul, map_inv₀, map_one, map_natCast, one_div, div_eq_mul_inv, one_mul]
  exact congrArg (fun p : PowerSeries k => HahnSeries.ofPowerSeries ℤ k p) h

@[simp] theorem formalLaurentExponential_zero :
    formalLaurentExponential (0 : k) = 1 := by
  rw [formalLaurentExponential_eq_rescale_exp, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, map_one]

/-- Multiplication of formal Laurent exponentials adds their phases. -/
theorem formalLaurentExponential_mul (a b : k) :
    formalLaurentExponential a * formalLaurentExponential b =
      formalLaurentExponential (a + b) := by
  simp only [formalLaurentExponential_eq_rescale_exp, ← map_mul,
    PowerSeries.exp_mul_exp_eq_exp_add]

private theorem formalLaurentExponential_pow (a : k) (n : ℕ) :
    formalLaurentExponential a ^ n = formalLaurentExponential ((n : ℚ) • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, formalLaurentExponential_mul, Nat.cast_succ, add_smul, one_smul]

private theorem formalLaurentExponential_finset_prod {ι : Type*}
    (s : Finset ι) (a : ι → k) :
    (∏ i ∈ s, formalLaurentExponential (a i)) =
      formalLaurentExponential (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, formalLaurentExponential_mul]

private def monomialPhase {ι : Type*} (phase : ι → k) (m : ι →₀ ℕ) : k :=
  m.sum (fun i n => (n : ℚ) • phase i)

private theorem formalLaurentExponential_monomial {ι : Type*}
    (phase : ι → k) (m : ι →₀ ℕ) :
    (m.prod fun i n => formalLaurentExponential (phase i) ^ n) =
      formalLaurentExponential (monomialPhase phase m) := by
  simpa only [Finsupp.prod, Finsupp.sum, monomialPhase, formalLaurentExponential_pow] using
    formalLaurentExponential_finset_prod m.support (fun i => (m i : ℚ) • phase i)

private theorem monomialPhase_injective {ι : Type*}
    (phase : ι → k) (hphase : LinearIndependent ℚ phase) :
    Function.Injective (monomialPhase phase) := by
  classical
  let g : (ι →₀ ℕ) → (ι →₀ ℚ) := Finsupp.mapRange (fun n : ℕ => (n : ℚ)) Nat.cast_zero
  have hg : Function.Injective g :=
    Finsupp.mapRange_injective _ _ Nat.cast_injective
  have he (m : ι →₀ ℕ) :
      Finsupp.linearCombination ℚ phase (g m) = monomialPhase phase m := by
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_mapRange_index (fun i => zero_smul ℚ (phase i))
  intro m n hmn
  apply hg
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hphase)
  rw [he, he, hmn]

/-- Exponentials of rationally independent phases are algebraically independent over `k(z)`. -/
theorem algebraicIndependent_formalLaurentExponentials {ι : Type*}
    (phase : ι → k) (hphase : LinearIndependent ℚ phase) :
    AlgebraicIndependent (RatFunc k) (fun i => formalLaurentExponential (phase i)) := by
  classical
  let v (m : ι →₀ ℕ) := formalLaurentExponential (monomialPhase phase m)
  have hli : LinearIndependent (RatFunc k) v :=
    linearIndependent_formalLaurentExponentials.comp _ (monomialPhase_injective phase hphase)
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hsum : ∑ m ∈ p.support, p.coeff m • v m = 0 := by
    rw [p.as_sum] at hp
    simpa only [map_sum, MvPolynomial.aeval_monomial, formalLaurentExponential_monomial,
      v, Algebra.smul_def] using hp
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ p.support
  · exact (linearIndependent_iff'.mp hli) p.support (fun n => p.coeff n) hsum m hm
  · exact MvPolynomial.not_mem_support_iff.mp hm

end EValuesFactorization
