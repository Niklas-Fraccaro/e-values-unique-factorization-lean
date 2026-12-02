import EValuesFactorization.GenericRationalTaylor

/-! Analytic translation by an ordinary point of a closed Tate disk. -/

noncomputable section

open Finset IsUltrametricDist Polynomial UniformSpace.Completion
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {r : ℝ≥0} [Fact (0 < r)] {c : K}

omit [Fact (0 < r)] in
private theorem gaussNNNorm_eval_le (hc : ‖c‖₊ ≤ r) (P : K[X]) :
    ‖P.eval c‖₊ ≤ gaussNNNorm r P := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine nnnorm_sum_le_of_forall_le fun n _ => ?_
  rw [nnnorm_mul, nnnorm_pow]
  exact (mul_le_mul_left' (pow_le_pow_left₀ (zero_le _) hc n) _).trans
    (gaussNNNorm_coeff_le r P n)

private def shiftPolynomial (c : K) : GaussPolynomial K r →+* GaussPolynomial K r :=
  (Polynomial.taylorAlgHom c).toRingHom

omit [Fact (0 < r)] in
private theorem gaussNNNorm_shiftPolynomial_le (hc : ‖c‖₊ ≤ r) (P : GaussPolynomial K r) :
    gaussNNNorm r (shiftPolynomial c P : K[X]) ≤ gaussNNNorm r (P : K[X]) := by
  apply Finset.sup_le
  intro n _
  change ‖(Polynomial.taylor c (P : K[X])).coeff n‖₊ * r ^ n ≤ gaussNNNorm r (P : K[X])
  rw [Polynomial.taylor_coeff]
  exact (mul_le_mul_right' (gaussNNNorm_eval_le hc _) (r ^ n)).trans
    (gaussNNNorm_hasseDeriv_mul_pow_le r (P : K[X]) n)

private theorem shiftPolynomial_lipschitz (hc : ‖c‖₊ ≤ r) :
    LipschitzWith 1 (shiftPolynomial (r := r) c) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [dist_eq_norm, ← map_sub (shiftPolynomial c), dist_eq_norm, NNReal.coe_one, one_mul]
  exact_mod_cast gaussNNNorm_shiftPolynomial_le hc (P - Q)

private def shiftRingHom (hc : ‖c‖₊ ≤ r) : TateDisk K r →+* TateDisk K r :=
  mapRingHom (shiftPolynomial c) (shiftPolynomial_lipschitz hc).continuous

/-- Substituting `c + X` at any point in the closed disk acts on its
completed Gauss algebra. -/
def shift (hc : ‖c‖₊ ≤ r) : TateDisk K r →ₐ[K] TateDisk K r where
  __ := shiftRingHom hc
  commutes' a := by
    let P : GaussPolynomial K r := C a
    change UniformSpace.Completion.map (shiftPolynomial c) (P : TateDisk K r) =
      (P : TateDisk K r)
    rw [UniformSpace.Completion.map_coe (shiftPolynomial_lipschitz hc).uniformContinuous]
    congr 1
    change Polynomial.taylor c (C a) = C a
    simp

theorem continuous_shift (hc : ‖c‖₊ ≤ r) : Continuous (shift hc : TateDisk K r → TateDisk K r) :=
  UniformSpace.Completion.continuous_map

@[simp] theorem shift_coe (hc : ‖c‖₊ ≤ r) (P : GaussPolynomial K r) :
    shift hc (P : TateDisk K r) =
      let Q : GaussPolynomial K r := Polynomial.taylor c (P : K[X])
      (Q : TateDisk K r) :=
  UniformSpace.Completion.map_coe (shiftPolynomial_lipschitz hc).uniformContinuous P

end EValuesFactorization.TateDisk
