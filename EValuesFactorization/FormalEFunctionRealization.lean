import EValuesFactorization.FactorialSeriesConvergence
import WideE.Taylor
import OrdinaryAnalyticODETransfer
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Realization of formal factorial series with a scalar polynomial ODE. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE Filter
open scoped Topology BigOperators

local notation "k₀" => WideE.AlgebraicComplex
private def chosenCoefficientEmbedding : k₀ →+* ℂ :=
  (algebraicClosure ℚ ℂ).val.toRingHom

/-- The literal formal complex Taylor series of algebraic factorial coefficients. -/
def factorialFormalSeries (a : ℕ → k₀) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (a n : ℂ) / (n.factorial : ℂ))

/-- A nonzero scalar polynomial differential operator annihilates the formal series. -/
def HasFormalFactorialODE (a : ℕ → k₀) : Prop :=
  ∃ m : ℕ, ∃ p : Fin (m + 1) → Polynomial k₀, (∃ i, p i ≠ 0) ∧
    (∑ i, ((p i).map chosenCoefficientEmbedding : PowerSeries ℂ) *
      (PowerSeries.derivative ℂ)^[i.val] (factorialFormalSeries a)) = 0

private theorem formalFactorial_sum_data (a : ℕ → k₀)
    (hOn : HasFPowerSeriesOnBall (exponentialGeneratingFunction (fun n => (a n : ℂ)))
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ) / (n.factorial : ℂ))) 0 ⊤)
    (hODE : HasFormalFactorialODE a) :
    let f := exponentialGeneratingFunction (fun n => (a n : ℂ))
    Differentiable ℂ f ∧ HasFactorialExpansion f a ∧ HasAlgebraicPolynomialODE f := by
  let f := exponentialGeneratingFunction (fun n => (a n : ℂ))
  have hAnalytic : AnalyticOnNhd ℂ f Set.univ :=
    fun z _ => hOn.analyticAt_of_mem (by simp)
  refine ⟨fun z => (hAnalytic z (Set.mem_univ _)).differentiableAt, ?_, ?_⟩
  · intro z
    have hs := hOn.hasSum (y := z) (by simp)
    rw [zero_add] at hs
    convert hs using 1
    funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_mul_eq_mul_div]
  · obtain ⟨m, p, hp, hFormal⟩ := hODE
    let G (z : ℂ) := ∑ i, ((p i).map chosenCoefficientEmbedding).eval z * iteratedDeriv i.val f z
    have hAt : HasFPowerSeriesAt f
        (FormalMultilinearSeries.ofScalars ℂ
          (fun n => PowerSeries.coeff ℂ n (factorialFormalSeries a))) 0 := by
      simpa only [factorialFormalSeries, PowerSeries.coeff_mk] using hOn.hasFPowerSeriesAt
    have hLocal : G =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) :=
      ordinary_series_scalar_ode_eventually f (factorialFormalSeries a) (m + 1)
        (fun i => (p i).map chosenCoefficientEmbedding) hAt hFormal
    have hG : AnalyticOnNhd ℂ G Set.univ := by
      apply Finset.univ.analyticOnNhd_sum
      intro i _
      apply (AnalyticOnNhd.eval_polynomial ((p i).map chosenCoefficientEmbedding)).mul
      rw [iteratedDeriv_eq_iterate]
      exact hAnalytic.iterated_deriv i.val
    have hGlobal := hG.eq_of_eventuallyEq analyticOnNhd_const hLocal
    refine ⟨m, p, hp, fun z => ?_⟩
    simpa only [G, chosenCoefficientEmbedding, Polynomial.eval_map] using congrFun hGlobal z

/-- Formal strict arithmetic and a polynomial ODE yield a genuine entire E-function
with the same factorial coefficients. -/
theorem exists_strictEFunction_of_formal (a : ℕ → k₀) (ha : HasStrictEArithmetic a)
    (hODE : HasFormalFactorialODE a) : ∃ f, IsStrictEFunction f ∧ HasFactorialExpansion f a := by
  obtain ⟨C, _, hC⟩ := strictEArithmetic_chosen_bound ha
  have hOn := geometric_egf_hasFPowerSeriesOnBall (fun n => (a n : ℂ)) C hC
  obtain ⟨hd, hs, ho⟩ := formalFactorial_sum_data a hOn hODE
  exact ⟨_, ⟨a, hd, hs, ho, ha⟩, hs⟩

/-- The wide arithmetic class has the same realization. The polynomial ODE
forces all factorial coefficients to lie in a common number field. -/
theorem exists_wideEFunction_of_formal (a : ℕ → k₀) (ha : HasWideEArithmetic a)
    (hODE : HasFormalFactorialODE a) :
    ∃ f, IsWideEFunction f ∧ HasFactorialExpansion f a := by
  obtain ⟨C, _, hC⟩ := ha.chosen_bound (1 / 2) (by norm_num)
  have hOn := subfactorial_egf_hasFPowerSeriesOnBall (fun n => (a n : ℂ)) C hC
  obtain ⟨hd, hs, ho⟩ := formalFactorial_sum_data a hOn hODE
  exact ⟨_, wideEFunction_of_expansion hd hs ho ha, hs⟩

end EValuesFactorization
