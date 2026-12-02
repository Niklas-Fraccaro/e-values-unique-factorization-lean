import EValuesFactorization.GaussDerivativeBound
import EValuesFactorization.CompletedGaussPoint
import EValuesFactorization.TateDiskDerivative

/-! Bounded ordinary differentiation on the completed rational Gauss field. -/

noncomputable section

open StrictEUnit UniformSpace.Completion
open scoped NNReal Polynomial

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ≥0}

private theorem gaussRationalDerivative_sub (hr : 0 < r) (f g : GaussRationalField K hr) :
    gaussRationalDerivative hr (f - g) = gaussRationalDerivative hr f - gaussRationalDerivative hr g :=
  map_sub stage14_rationalOrdinaryDerivation (f : RatFunc K) (g : RatFunc K)

private theorem gaussRationalDerivative_lipschitz (hr : 0 < r) :
    LipschitzWith r⁻¹ (gaussRationalDerivative (K := K) hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← gaussRationalDerivative_sub]
  exact_mod_cast nnnorm_gaussRationalDerivative_le hr (f - g)

/-- Continuous extension of ordinary rational differentiation to the Gauss completion. -/
def completedGaussDerivative (hr : 0 < r) : CompletedGaussField K hr → CompletedGaussField K hr :=
  UniformSpace.Completion.map (gaussRationalDerivative hr)

theorem continuous_completedGaussDerivative (hr : 0 < r) :
    Continuous (completedGaussDerivative (K := K) hr) := UniformSpace.Completion.continuous_map

@[simp] theorem completedGaussDerivative_coe (hr : 0 < r) (f : GaussRationalField K hr) :
    completedGaussDerivative hr (f : CompletedGaussField K hr) =
      ↑(gaussRationalDerivative hr f) :=
  UniformSpace.Completion.map_coe (gaussRationalDerivative_lipschitz hr).uniformContinuous f

/-- The operator bound on the rational derivation persists in the completion. -/
theorem nnnorm_completedGaussDerivative_le (hr : 0 < r) (f : CompletedGaussField K hr) :
    ‖completedGaussDerivative hr f‖₊ ≤ r⁻¹ * ‖f‖₊ := by
  change ‖completedGaussDerivative hr f‖ ≤ (↑r⁻¹ : ℝ) * ‖f‖
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (continuous_completedGaussDerivative hr).norm (continuous_const.mul continuous_norm)
  | ih a =>
    rw [completedGaussDerivative_coe, norm_coe, norm_coe]
    exact_mod_cast nnnorm_gaussRationalDerivative_le hr a

theorem completedGaussDerivative_add (hr : 0 < r) (f g : CompletedGaussField K hr) :
    completedGaussDerivative hr (f + g) = completedGaussDerivative hr f + completedGaussDerivative hr g := by
  induction f, g using UniformSpace.Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq ((continuous_completedGaussDerivative hr).comp continuous_add)
    exact ((continuous_completedGaussDerivative hr).comp continuous_fst).add
      ((continuous_completedGaussDerivative hr).comp continuous_snd)
  | ih a b =>
    rw [← coe_add, completedGaussDerivative_coe, completedGaussDerivative_coe, completedGaussDerivative_coe,
      ← coe_add]
    exact congrArg (fun z : GaussRationalField K hr => (z : CompletedGaussField K hr))
      (map_add stage14_rationalOrdinaryDerivation (a : RatFunc K) (b : RatFunc K))

theorem completedGaussDerivative_mul (hr : 0 < r) (f g : CompletedGaussField K hr) :
    completedGaussDerivative hr (f * g) = f * completedGaussDerivative hr g + g * completedGaussDerivative hr f := by
  induction f, g using UniformSpace.Completion.induction_on₂ with
  | hp =>
    apply isClosed_eq ((continuous_completedGaussDerivative hr).comp continuous_mul)
    exact (continuous_fst.mul ((continuous_completedGaussDerivative hr).comp continuous_snd)).add
      (continuous_snd.mul ((continuous_completedGaussDerivative hr).comp continuous_fst))
  | ih a b =>
    rw [← coe_mul, completedGaussDerivative_coe, completedGaussDerivative_coe, completedGaussDerivative_coe,
      ← coe_mul, ← coe_mul, ← coe_add]
    have h := Derivation.leibniz stage14_rationalOrdinaryDerivation (a : RatFunc K) (b : RatFunc K)
    simp only [smul_eq_mul] at h
    exact congrArg (fun z : GaussRationalField K hr => (z : CompletedGaussField K hr)) h

theorem completedGaussDerivative_div (hr : 0 < r) (f g : CompletedGaussField K hr) (hg : g ≠ 0) :
    completedGaussDerivative hr (f / g) =
      (completedGaussDerivative hr f * g - f * completedGaussDerivative hr g) / g ^ 2 := by
  let D := completedGaussDerivative (K := K) hr
  have h := completedGaussDerivative_mul hr (f / g) g
  rw [div_mul_cancel₀ _ hg] at h
  change D f = (f / g) * D g + g * D (f / g) at h
  apply (eq_div_iff (pow_ne_zero 2 hg)).mpr
  calc
    _ = (g * D (f / g)) * g := by ring
    _ = (D f - (f / g) * D g) * g := by rw [h, add_sub_cancel_left]
    _ = D f * g - f * D g := by
      rw [sub_mul, mul_right_comm (f / g), div_mul_cancel₀ _ hg]

private def includeRational (hr : 0 < r) : RatFunc K →+* CompletedGaussField K hr :=
  (UniformSpace.Completion.coeRingHom : GaussRationalField K hr →+* CompletedGaussField K hr)

private theorem completedGaussDerivative_includeRational (hr : 0 < r) (f : RatFunc K) :
    completedGaussDerivative hr (includeRational hr f) =
      includeRational hr (stage14_rationalOrdinaryDerivation f) :=
  completedGaussDerivative_coe hr (show GaussRationalField K hr from f)

theorem completedGaussDerivative_algebraMap (hr : 0 < r) (a : K) :
    completedGaussDerivative hr (algebraMap K (CompletedGaussField K hr) a) = 0 := by
  change completedGaussDerivative hr (includeRational hr (algebraMap K (RatFunc K) a)) = 0
  rw [completedGaussDerivative_includeRational, Derivation.map_algebraMap, map_zero]

/-- Ordinary differentiation on the Gauss completion as a derivation over
the constant field. -/
def completedGaussDerivation (hr : 0 < r) :
    Derivation K (CompletedGaussField K hr) (CompletedGaussField K hr) where
  toFun := completedGaussDerivative hr
  map_add' := completedGaussDerivative_add hr
  map_smul' a z := by
    simp only [RingHom.id_apply, Algebra.smul_def, completedGaussDerivative_mul,
      completedGaussDerivative_algebraMap, mul_zero, add_zero]
  map_one_eq_zero' := by
    simpa only [map_one] using completedGaussDerivative_algebraMap hr (1 : K)
  leibniz' f g := completedGaussDerivative_mul hr f g

private theorem eval₂_completedGaussPoint (hr : 0 < r) (P : K[X]) :
    P.eval₂ (algebraMap K (CompletedGaussField K hr)) (CompletedGaussField.point hr) =
      includeRational hr (algebraMap K[X] (RatFunc K) P) := by
  let F : K[X] →ₐ[K] CompletedGaussField K hr :=
    { (includeRational hr).comp (algebraMap K[X] (RatFunc K)) with
      commutes' := fun a => by
        change includeRational hr (algebraMap K[X] (RatFunc K) (Polynomial.C a)) =
          algebraMap K (CompletedGaussField K hr) a
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
        rfl }
  have hX : F Polynomial.X = CompletedGaussField.point (K := K) hr := by
    change includeRational hr (algebraMap K[X] (RatFunc K) Polynomial.X) = CompletedGaussField.point hr
    rw [RatFunc.algebraMap_X]
    rfl
  rw [← hX]
  exact Polynomial.eval₂_algebraMap_X P F

/-- Evaluation at the canonical Gauss point intertwines the Tate-disk and
completed Gauss field derivatives. -/
theorem completedGaussDerivative_evalGaussPoint [Fact (0 < r)]
    (f : TateDisk K r) :
    let hr : 0 < r := Fact.out
    let ev := TateDisk.evalGaussPoint (CompletedGaussField.isGaussPoint (K := K) hr)
    completedGaussDerivative hr (ev f) = ev (TateDisk.derivative f) := by
  let hr : 0 < r := Fact.out
  let ht := CompletedGaussField.isGaussPoint (K := K) hr
  let ev : TateDisk K r →+* CompletedGaussField K hr := TateDisk.evalGaussPoint ht
  change completedGaussDerivative hr (ev f) = ev (TateDisk.derivative f)
  have hev : Continuous ev := (TateDisk.isometry_evalGaussPoint ht).continuous
  have hPoly (P : K[X]) : ev (↑(show GaussPolynomial K r from P) : TateDisk K r) =
      includeRational hr (algebraMap K[X] (RatFunc K) P) := by
    change PowerSeries.constantCoeff (CompletedGaussField K hr)
      (TateDisk.taylor r (TateDisk.translateToGaussPoint ht
        (↑(show GaussPolynomial K r from P) : TateDisk K r))) = _
    rw [TateDisk.taylor_translateToGaussPoint_coe, constantCoeff_polynomialTaylorAt]
    exact eval₂_completedGaussPoint hr P
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_completedGaussDerivative hr).comp hev)
      (hev.comp TateDisk.continuous_derivative)
  | ih P =>
    rw [TateDisk.derivative_coe, hPoly, hPoly, completedGaussDerivative_includeRational,
      stage14_rationalOrdinaryDerivation_polynomial]

/-- The inclusion of the constant field in its completed Gauss field preserves norms. -/
theorem norm_algebraMap_completedGaussField (hr : 0 < r) (a : K) :
    ‖algebraMap K (CompletedGaussField K hr) a‖ = ‖a‖ := by
  have h := CompletedGaussField.isGaussPoint (K := K) hr (Polynomial.C a)
  rw [Polynomial.eval₂_C, gaussNNNorm_C] at h
  exact congrArg NNReal.toReal h

/-- The completed Gauss field inherits the p-adic normed algebra structure on constants. -/
def completedGaussPadicNormedAlgebra (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hr : 0 < r) :
    NormedAlgebra ℚ_[p] (CompletedGaussField K hr) := by
  letI : Algebra ℚ_[p] (CompletedGaussField K hr) :=
    Algebra.compHom (CompletedGaussField K hr) (algebraMap ℚ_[p] K)
  refine { ‹Algebra ℚ_[p] (CompletedGaussField K hr)› with norm_smul_le := ?_ }
  intro a z
  rw [Algebra.smul_def]
  change ‖algebraMap K (CompletedGaussField K hr) (algebraMap ℚ_[p] K a) * z‖ ≤ ‖a‖ * ‖z‖
  rw [norm_mul, norm_algebraMap_completedGaussField, norm_algebraMap']

end EValuesFactorization
