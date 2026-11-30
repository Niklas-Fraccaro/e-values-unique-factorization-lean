import EValuesFactorization.Values
import EValuesFactorization.LaurentElimination
import WideE.WideFiberInjectivity

/-! Functional independence of algebraic exponentials and specialization at one. -/

open scoped WideE

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial

local notation "k" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k
local notation "D" => WideE.widePuncturedDerivation

private theorem isWideEFunction_exp (b : k) :
    IsWideEFunction (fun z : ℂ => Complex.exp ((b : ℂ) * z)) :=
  isWideEFunction_of_strict (by
    simpa using StrictEUnit.algebraic_scalar_exp_isStrictEFunction 1 b)

private def puncturedExponential (b : k) : WidePunctured :=
  restrictWide (isWideEFunction_exp b)

@[simp] private theorem puncturedExponential_evaluation (b : k) (z : ℂˣ) :
    puncturedEvaluation z (puncturedExponential b) = Complex.exp ((b : ℂ) * (z : ℂ)) :=
  rfl

private theorem puncturedExponential_derivative (b : k) :
    D (puncturedExponential b) = (C b : R) • puncturedExponential b := by
  apply Subtype.ext
  funext z
  change puncturedDerivative (puncturedExponential b).val z =
    puncturedEvaluation z ((C b : R) • puncturedExponential b)
  rw [puncturedDerivative_of_restriction (u := (puncturedExponential b).val)
    (f := fun w : ℂ => Complex.exp ((b : ℂ) * w)) (fun _ => rfl) z,
    puncturedEvaluation_smul, eval₂_C, puncturedExponential_evaluation]
  have h := (Complex.hasDerivAt_exp ((b : ℂ) * (z : ℂ))).comp (z : ℂ)
    ((hasDerivAt_id (z : ℂ)).const_mul (b : ℂ))
  have heq : deriv (fun w : ℂ => Complex.exp ((b : ℂ) * w)) (z : ℂ) =
      Complex.exp ((b : ℂ) * (z : ℂ)) * (b : ℂ) := by
    simpa only [Function.comp_def, mul_one] using h.deriv
  change _ = (b : ℂ) * Complex.exp ((b : ℂ) * (z : ℂ))
  exact heq.trans (mul_comm _ _)

private theorem puncturedExponential_derivative_smul (p : R) (b : k) :
    D (p • puncturedExponential b) =
      (laurentDerivation p + C b * p) • puncturedExponential b := by
  rw [widePuncturedDerivation_smul, puncturedExponential_derivative, smul_smul, add_smul]
  rw [mul_comm p]

private theorem puncturedLaurentEmbedding_injective :
    Function.Injective WideE.puncturedLaurentEmbedding := by
  change Function.Injective WideE.puncturedLaurentEmbedding.toRingHom
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have ht := WideE.laurentDerivation_stable_ideal_eq_top _ (fun p hp => by
    change WideE.puncturedLaurentEmbedding (WideE.laurentDerivation p) = 0
    change WideE.puncturedLaurentEmbedding p = 0 at hp
    rw [← WideE.puncturedLaurentEmbedding_derivation, hp, map_zero]) h
  have h1 : (1 : R) ∈ RingHom.ker WideE.puncturedLaurentEmbedding.toRingHom := by rw [ht]; trivial
  change WideE.puncturedLaurentEmbedding (1 : R) = 0 at h1
  rw [map_one] at h1
  have hz := congrArg (fun f : WidePunctured => puncturedEvaluation 1 f) h1
  simp at hz

private theorem eq_zero_of_exponential_smul_eq_zero {p : R} {b : k}
    (h : p • puncturedExponential b = 0) : p = 0 := by
  refine puncturedLaurentEmbedding_injective ?_
  rw [map_zero]
  apply Subtype.ext
  funext z
  have hz : puncturedEvaluation z (p • puncturedExponential b) = 0 := by simp [h]
  rw [puncturedEvaluation_smul, ← puncturedLaurentEmbedding_eval,
    puncturedExponential_evaluation] at hz
  exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)

private theorem linearIndependent_puncturedExponentials :
    LinearIndependent R puncturedExponential := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro c hc b hbs
    by_cases hca : c a = 0
    · have hrest : ∑ i ∈ s, c i • puncturedExponential i = 0 := by
        simpa only [Finset.sum_insert has, hca, zero_smul, zero_add] using hc
      exact (Finset.mem_insert.mp hbs).elim (fun hab => hab.symm ▸ hca) (ih c hrest b)
    · let d (i : k) : R := laurentDerivation (c i) + C i * c i
      let e (i : k) : R := c a * d i - d a * c i
      have hd : ∑ i ∈ insert a s, d i • puncturedExponential i = 0 := by
        have h := congrArg (fun f : WidePunctured => D f) hc
        simpa only [map_sum, puncturedExponential_derivative_smul, d, map_zero] using h
      have he : ∑ i ∈ insert a s, e i • puncturedExponential i = 0 := by
        simp only [e, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
          hd, hc, smul_zero, sub_zero]
      have hea : e a = 0 := by simp [e, mul_comm]
      have hrest : ∑ i ∈ s, e i • puncturedExponential i = 0 := by
        simpa only [Finset.sum_insert has, hea, zero_smul, zero_add] using he
      have hcoeff (i : k) (his : i ∈ s) : c i = 0 := by
        by_cases hci : c i = 0
        · exact hci
        · have hai : a ≠ i := fun hai => has (hai.symm ▸ his)
          exact False.elim ((exponentialEliminationCoefficient_ne_zero hca hci hai) (ih e hrest i his))
      have hterm : c a • puncturedExponential a = 0 := by
        rwa [Finset.sum_insert has, Finset.sum_eq_zero
          (fun i hi => by rw [hcoeff i hi, zero_smul]), add_zero] at hc
      exact False.elim (hca (eq_zero_of_exponential_smul_eq_zero hterm))

/-- Lindemann–Weierstrass for algebraic complex numbers, by the wide E-function fiber. -/
theorem exponentialIndependence : ExponentialIndependence := by
  let h := linearIndependent_puncturedExponentials
  let M := Submodule.span R (Set.range puncturedExponential)
  have hstable : ∀ x ∈ M, D x ∈ M := by
    intro x hx
    change x ∈ Submodule.span R (Set.range puncturedExponential) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [puncturedExponential_derivative]
      exact
        Submodule.smul_mem M _ (Submodule.subset_span (Set.mem_range_self b))
    | zero => simpa only [map_zero] using (Submodule.zero_mem M)
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem M hx hy
    | smul p x hx hDx =>
      rw [widePuncturedDerivation_smul]
      exact Submodule.add_mem M (Submodule.smul_mem M _ hx) (Submodule.smul_mem M _ hDx)
  have hb := WideE.linearIndependent_wideBasisValues hstable (Basis.span h)
  change LinearIndependent k (fun b : k => Complex.exp (b : ℂ))
  convert hb using 1
  funext b
  rw [Basis.span_apply, puncturedExponential_evaluation]
  simp

local instance : Algebra k exponentialAlgebra := exponentialAlgebra.algebra

/-- Finite sums of algebraic exponentials form the group algebra of the additive group of `k`. -/
def algebraicExponentialGroupAlgebraEquiv : AddMonoidAlgebra k k ≃ₐ[k] exponentialAlgebra :=
  exponentialEquiv exponentialIndependence

end EValuesFactorization
