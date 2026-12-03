import GeneralizedLogLaplaceLinear

/-! The Fourier transform of a logarithmic block with a nonintegral exponent. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] [CharZero K]

local notation "L" => LaurentSeries (Polynomial K)

private theorem generalizedLogLaplaceLinear_bijective (a : K)
    (ha : ∀ n : ℤ, a ≠ (n : K)) :
    Function.Bijective (generalizedLogLaplaceLinear a (logMixing_noninteger_forward_nonzero a ha)) := by
  let hn := logMixing_noninteger_forward_nonzero a ha
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro s hs
    rw [Submodule.mem_bot]
    exact (generalizedLogLaplaceSeries_noninteger_kernel a ha s).mp (LinearMap.mem_ker.mp hs)
  · intro s
    let t : L := single (1 : ℤ) (1 : Polynomial K) * s
    have ht (n : ℤ) : t.coeff n = s.coeff (n - 1) := by
      dsimp only [t]
      conv_lhs => rw [show n = (n - 1) + 1 by omega, coeff_single_mul_add, one_mul]
    have hPreimage (n : ℤ) : ∃ p : Polynomial K,
        logMixingMode a (n - 1) p = (-1 : K) ^ (n - 1) • t.coeff n ∧
        (t.coeff n = 0 → p = 0) := by
      by_cases hz : t.coeff n = 0
      · exact ⟨0, by rw [logMixingMode_zero a hn, hz, smul_zero], fun _ => rfl⟩
      · obtain ⟨p, hp, _⟩ := logMixingMode_noninteger_bounded_preimage a ha (n - 1)
          ((-1 : K) ^ (n - 1) • t.coeff n)
        exact ⟨p, hp, fun h => (hz h).elim⟩
    choose p hp hzero using hPreimage
    let u : L := ⟨p, t.isPWO_support.mono (fun n hn hz => hn (hzero n hz))⟩
    refine ⟨u, ?_⟩
    apply HahnSeries.ext
    funext n
    change (generalizedLogLaplaceSeries a hn u).coeff n = s.coeff n
    rw [generalizedLogLaplaceSeries_coeff]
    have h := hp (n + 1)
    rw [add_sub_cancel_right, ht, add_sub_cancel_right] at h
    change (-1 : K) ^ n • logMixingMode a n (p (n + 1)) = s.coeff n
    rw [h, ← mul_smul, ← mul_zpow]
    simp

/-- Inverting the signed logarithmic Laplace map gives a linear equivalence
from an original nonintegral exponent block to its Fourier block. -/
def fourierLogBlockEquiv (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) : L ≃ₗ[K] L :=
  (LinearEquiv.ofBijective
    (generalizedLogLaplaceLinear a (logMixing_noninteger_forward_nonzero a ha))
    (generalizedLogLaplaceLinear_bijective a ha)).symm

theorem fourierLogBlockEquiv_laplace (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) (s : L) :
    generalizedLogLaplaceSeries a (logMixing_noninteger_forward_nonzero a ha)
      (fourierLogBlockEquiv a ha s) = s :=
  (fourierLogBlockEquiv a ha).symm_apply_apply s

/-- Fourier transformation preserves a common bound on logarithmic degree. -/
theorem fourierLogBlockEquiv_degree_bound (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) (s : L) (d : ℕ)
    (hs : ∀ n, (s.coeff n).natDegree ≤ d) :
    ∀ n, ((fourierLogBlockEquiv a ha s).coeff n).natDegree ≤ d := by
  obtain ⟨u, hu, hDegree, _⟩ := generalizedLogLaplaceSeries_noninteger_bounded_surjective a ha s d hs
  have h : fourierLogBlockEquiv a ha s = u :=
    (fourierLogBlockEquiv a ha).symm.injective ((fourierLogBlockEquiv_laplace a ha s).trans hu.symm)
  rw [h]
  exact hDegree

/-- The new multiplication coordinate acts as minus the original derivative. -/
theorem fourierLogBlockEquiv_negDerivative (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) (s : L) :
    fourierLogBlockEquiv a ha (logTargetNegativeDerivative a s) =
      logSourceZ (fourierLogBlockEquiv a ha s) := by
  let e := fourierLogBlockEquiv a ha
  change e (logTargetNegativeDerivative a s) = logSourceZ (e s)
  apply e.symm.injective
  have h := generalizedLogLaplaceLinear_Z a (logMixing_noninteger_forward_nonzero a ha) (e s)
  change e.symm (logSourceZ (e s)) = logTargetNegativeDerivative a (e.symm (e s)) at h
  simpa only [e.symm_apply_apply] using h.symm

/-- Differentiation in the new coordinate acts as original multiplication. -/
theorem fourierLogBlockEquiv_coordinate (a : K) (ha : ∀ n : ℤ, a ≠ (n : K)) (s : L) :
    fourierLogBlockEquiv a ha (logTargetX s) =
      reciprocalLogSeriesDerivative a (fourierLogBlockEquiv a ha s) := by
  let e := fourierLogBlockEquiv a ha
  change e (logTargetX s) = reciprocalLogSeriesDerivative a (e s)
  apply e.symm.injective
  have h := generalizedLogLaplaceLinear_Dz a (logMixing_noninteger_forward_nonzero a ha) (e s)
  change e.symm (reciprocalLogSeriesDerivative a (e s)) = logTargetX (e.symm (e s)) at h
  simpa only [e.symm_apply_apply] using h.symm

end EValuesFactorization
