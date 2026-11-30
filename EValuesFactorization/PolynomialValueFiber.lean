import EValuesFactorization.FormalLogIntegralTranscendence
import EValuesFactorization.ValueStageFiber
import Mathlib.RingTheory.Polynomial.Quotient

/-! A polynomial extension stays polynomial in the injective numerical fiber. -/

namespace EValuesFactorization

noncomputable section

section PolynomialFiber

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- A polynomial presentation commutes with quotient by an extended coefficient ideal. -/
def polynomialStageFiberEquiv (I : Ideal A) (e : S ≃ₐ[A] Polynomial A) :
    (S ⧸ I.map (algebraMap A S)) ≃+* Polynomial (A ⧸ I) := by
  have he : e.toRingHom.comp (algebraMap A S) = Polynomial.C := RingHom.ext e.commutes
  have h : I.map Polynomial.C = (I.map (algebraMap A S)).map e.toRingHom := by
    rw [Ideal.map_map, he]
  exact (Ideal.quotientEquiv _ _ e.toRingEquiv h).trans
    I.polynomialQuotientEquivQuotientPolynomial.symm

@[simp] theorem polynomialStageFiberEquiv_mk (I : Ideal A) (e : S ≃ₐ[A] Polynomial A) (s : S) :
    polynomialStageFiberEquiv I e (Ideal.Quotient.mk _ s) =
      (e s).map (Ideal.Quotient.mk I) := by
  unfold polynomialStageFiberEquiv
  rw [RingEquiv.trans_apply, Ideal.quotientEquiv_mk,
    Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk]
  rfl

end PolynomialFiber

section PolynomialEvaluation

variable {A T : Type*} [CommRing A] [CommRing T]

/-- The coefficient action determined by the constant polynomials in the evaluation. -/
def polynomialHomCoefficientAlgebra (φ : Polynomial A →+* T) : Algebra A T :=
  (φ.comp Polynomial.C).toAlgebra

/-- The image of the indeterminate in an injective polynomial evaluation is transcendental
over the image of the coefficient ring. -/
theorem transcendental_X_of_injective_polynomialHom
    (φ : Polynomial A →+* T) (hφ : Function.Injective φ) :
    letI : Algebra A T := polynomialHomCoefficientAlgebra φ
    Transcendental A (φ Polynomial.X) := by
  letI : Algebra A T := polynomialHomCoefficientAlgebra φ
  let ψ : Polynomial A →ₐ[A] T :=
    { φ with commutes' := fun _ => rfl }
  have h : Polynomial.aeval (φ Polynomial.X) = ψ := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  rw [transcendental_iff_injective, h]
  exact hφ

end PolynomialEvaluation

section Wide

open WideE LaurentPolynomial
open scoped WideE

local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex
local notation "π₀" => (T 1 - 1 : R₀)

local instance widePolynomialStageRing (S : Subalgebra R₀ WidePunctured) : CommRing S :=
  S.toCommRing

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable (A S : Subalgebra R₀ WidePunctured) [Algebra A S]
variable (hπ : algebraMap A S (algebraMap R₀ A π₀) = algebraMap R₀ S π₀)

include hπ

/-- At the ordinary point, a wider stage with a polynomial presentation has polynomial fiber. -/
def widePolynomialStageFiberEquiv (e : S ≃ₐ[A] Polynomial A) :
    (S ⧸ wideStageFiberIdeal S) ≃+* Polynomial (A ⧸ wideStageFiberIdeal A) := by
  have h : wideStageFiberIdeal S = (wideStageFiberIdeal A).map (algebraMap A S) := by
    rw [wideStageFiberIdeal, wideStageFiberIdeal, Ideal.map_span, Set.image_singleton,
      hπ]
  exact (Ideal.quotEquivOfEq h).trans (polynomialStageFiberEquiv _ e)

@[simp] theorem widePolynomialStageFiberEquiv_mk (e : S ≃ₐ[A] Polynomial A) (s : S) :
    widePolynomialStageFiberEquiv A S hπ e (Ideal.Quotient.mk _ s) =
      (e s).map (Ideal.Quotient.mk (wideStageFiberIdeal A)) := by
  unfold widePolynomialStageFiberEquiv
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, polynomialStageFiberEquiv_mk]

variable (e : S ≃ₐ[A] Polynomial A)
variable (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)

/-- The actual numerical evaluation of the polynomial fiber in the complex numbers. -/
def widePolynomialStageEvaluationHom : Polynomial (A ⧸ wideStageFiberIdeal A) →+* ℂ :=
  WideE.valueSubring.subtype.comp ((wideStageFiberEmbedding S hS).comp
    (widePolynomialStageFiberEquiv A S hπ e).symm.toRingHom)

theorem widePolynomialStageEvaluationHom_injective :
    Function.Injective (widePolynomialStageEvaluationHom A S hπ e hS) :=
  Subtype.val_injective.comp ((wideStageFiberEmbedding_injective S hS).comp
    (widePolynomialStageFiberEquiv A S hπ e).symm.injective)

/-- Evaluating a constant in the polynomial fiber evaluates the corresponding prefactor. -/
theorem widePolynomialStageEvaluationHom_C_class (a : A) :
    widePolynomialStageEvaluationHom A S hπ e hS (Polynomial.C (Ideal.Quotient.mk _ a)) =
      ((wideStageEvaluation S (algebraMap A S a)) : ℂ) := by
  have h : widePolynomialStageFiberEquiv A S hπ e (Ideal.Quotient.mk _ (algebraMap A S a)) =
      Polynomial.C (Ideal.Quotient.mk (wideStageFiberIdeal A) a) := by
    rw [widePolynomialStageFiberEquiv_mk, e.commutes]
    exact Polynomial.map_C _
  change ((wideStageFiberEmbedding S hS ((widePolynomialStageFiberEquiv A S hπ e).symm
    (Polynomial.C (Ideal.Quotient.mk _ a)))) : ℂ) = _
  rw [← h, RingEquiv.symm_apply_apply]
  rfl

/-- When the stage map is the actual inclusion, the coefficient action is the evaluation on `A`. -/
theorem widePolynomialStageEvaluationHom_C_class_of_inclusion (hAS : A ≤ S)
    (hAlg : ∀ a : A, algebraMap A S a = Subalgebra.inclusion hAS a) (a : A) :
    widePolynomialStageEvaluationHom A S hπ e hS (Polynomial.C (Ideal.Quotient.mk _ a)) =
      ((wideStageEvaluation A a) : ℂ) := by
  rw [widePolynomialStageEvaluationHom_C_class, hAlg]
  rfl

theorem widePolynomialStageEvaluationHom_X (f : S) (hf : e f = Polynomial.X) :
    widePolynomialStageEvaluationHom A S hπ e hS Polynomial.X = ((wideStageEvaluation S f) : ℂ) := by
  have h : widePolynomialStageFiberEquiv A S hπ e (Ideal.Quotient.mk _ f) = Polynomial.X := by
    rw [widePolynomialStageFiberEquiv_mk, hf, Polynomial.map_X]
  change ((wideStageFiberEmbedding S hS
    ((widePolynomialStageFiberEquiv A S hπ e).symm Polynomial.X)) : ℂ) = _
  rw [← h, RingEquiv.symm_apply_apply]
  rfl

/-- The value at one of the polynomial coordinate is transcendental over the evaluated coefficients. -/
theorem transcendental_widePolynomialStageEvaluation (f : S) (hf : e f = Polynomial.X) :
    letI : Algebra (A ⧸ wideStageFiberIdeal A) ℂ :=
      polynomialHomCoefficientAlgebra (widePolynomialStageEvaluationHom A S hπ e hS)
    Transcendental (A ⧸ wideStageFiberIdeal A) ((wideStageEvaluation S f) : ℂ) := by
  letI : Algebra (A ⧸ wideStageFiberIdeal A) ℂ :=
    polynomialHomCoefficientAlgebra (widePolynomialStageEvaluationHom A S hπ e hS)
  have h := transcendental_X_of_injective_polynomialHom
    (widePolynomialStageEvaluationHom A S hπ e hS)
    (widePolynomialStageEvaluationHom_injective A S hπ e hS)
  rw [widePolynomialStageEvaluationHom_X A S hπ e hS f hf] at h
  exact h

end Wide

section IntegralPhases

local notation "k₀" => StrictEUnit.AlgebraicComplex

/-- Exponentials of integral combinations of the selected phases already lie in their field. -/
theorem formalLaurentExponential_mem_coefficientField_of_mem_intSpan
    {ι : Type*} (phase : ι → k₀) {a : k₀} (ha : a ∈ Submodule.span ℤ (Set.range phase)) :
    formalLaurentExponential a ∈ formalExponentialCoefficientField phase := by
  let K := formalExponentialCoefficientField phase
  have hneg (b : k₀) : formalLaurentExponential (-b) = (formalLaurentExponential b)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [formalLaurentExponential_mul, add_neg_cancel, formalLaurentExponential_zero]
  let H : AddSubgroup k₀ :=
    { carrier := {b | formalLaurentExponential b ∈ K}
      zero_mem' := by
        change formalLaurentExponential (0 : k₀) ∈ K
        rw [formalLaurentExponential_zero]
        exact K.one_mem
      add_mem' := fun {b d} hb hd => by
        change formalLaurentExponential (b + d) ∈ K
        rw [← formalLaurentExponential_mul]
        exact K.mul_mem hb hd
      neg_mem' := fun {b} hb => by
        change formalLaurentExponential (-b) ∈ K
        rw [hneg]
        exact K.inv_mem hb }
  have hH : AddSubgroup.closure (Set.range phase) ≤ H := (AddSubgroup.closure_le H).mpr (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k₀ _ (Set.mem_range_self i))
  change a ∈ H
  apply hH
  rw [← Submodule.span_int_eq_addSubgroup_closure]
  exact ha

/-- The formal logarithmic integral is transcendental when the selected phases span one integrally. -/
theorem formalLogIntegral_transcendental_of_one_mem_intSpan {ι : Type*} (phase : ι → k₀)
    (hphase : LinearIndependent ℚ phase) (hOne : (1 : k₀) ∈ Submodule.span ℤ (Set.range phase)) :
    Transcendental (IntermediateField.adjoin (formalExponentialCoefficientField phase)
      ({formalLogCoordinate} : Set (LaurentSeries k₀))) formalLogIntegral :=
  formalLogIntegral_transcendental phase hphase
    (formalLaurentExponential_mem_coefficientField_of_mem_intSpan phase hOne)

end IntegralPhases

end

end EValuesFactorization
