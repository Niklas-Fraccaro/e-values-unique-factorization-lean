import EValuesFactorization.FrobeniusAffineRotation
import EValuesFactorization.TateDiskDivision
import EValuesFactorization.TateHasseDerivative
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Analytic Taylor expansion for short affine displacements in a Tate disk. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s : ℝ≥0} [Fact (0 < s)]

omit [IsUltrametricDist K] in
private theorem eval₂_add_eq_sum_hasseDeriv {A : Type*} [CommRing A] (φ : K →+* A)
    (u v : A) (Q : K[X]) :
    Q.eval₂ φ (u + v) = ∑ n ∈ Finset.range (Q.natDegree + 1), v ^ n * (hasseDeriv n Q).eval₂ φ u := by
  have hDegree : (Polynomial.taylor u (Q.map φ)).natDegree < Q.natDegree + 1 := by
    rw [Polynomial.natDegree_taylor]
    exact (show (Q.map φ).natDegree ≤ Q.natDegree from Polynomial.natDegree_map_le).trans_lt
      (Nat.lt_succ_self _)
  have hMap (n : ℕ) : Polynomial.hasseDeriv n (Q.map φ) = (Polynomial.hasseDeriv n Q).map φ := by
    apply Polynomial.ext
    intro k
    simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_map, map_mul, map_natCast]
  rw [Polynomial.eval₂_eq_eval_map, add_comm u v, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' hDegree]
  simp only [Polynomial.taylor_coeff, hMap, Polynomial.eval_map, mul_comm]

/-- The displacement of the centered affine rotation. -/
def affineRootDisplacement (ζ t : K) : TateDisk K s :=
  ofPolynomial (Polynomial.C (ζ - 1) * (Polynomial.X + Polynomial.C t))

theorem nnnorm_affineRootDisplacement_le {ζ t : K} (hst : s ≤ ‖t‖₊) :
    ‖affineRootDisplacement (s := s) ζ t‖₊ ≤ ‖(ζ - 1) * t‖₊ := by
  rw [affineRootDisplacement, map_mul, map_add]
  have hC (a : K) : ofPolynomial (r := s) (Polynomial.C a) = algebraMap K (TateDisk K s) a := rfl
  have hNormC (a : K) : ‖ofPolynomial (r := s) (Polynomial.C a)‖₊ = ‖a‖₊ := by
    rw [hC, nnnorm_algebraMap']
  have hX : ‖ofPolynomial (K := K) (r := s) Polynomial.X‖₊ = s := by
    simp [gaussNNNorm, Polynomial.support_X, Polynomial.coeff_X]
  refine (nnnorm_mul_le _ _).trans ?_
  rw [hNormC, nnnorm_mul]
  apply mul_le_mul_left'
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans (by rw [hX, hNormC, max_eq_right hst])

private def hasseSubstitutionTerm (δ : TateDisk K s) (n : ℕ) : TateDisk K s →L[K] TateDisk K s where
  toFun f := δ ^ n * hasseDerivative n f
  map_add' f g := by
    change δ ^ n * hasseDerivativeLinear n (f + g) =
      δ ^ n * hasseDerivativeLinear n f + δ ^ n * hasseDerivativeLinear n g
    rw [map_add, mul_add]
  map_smul' c f := by
    change δ ^ n * hasseDerivativeLinear n (c • f) = c • (δ ^ n * hasseDerivativeLinear n f)
    rw [map_smul, mul_smul_comm]
  cont := continuous_const.mul (continuous_hasseDerivative n)

private theorem norm_hasseSubstitutionTerm_le (δ : TateDisk K s) (n : ℕ) :
    ‖hasseSubstitutionTerm δ n‖ ≤ (‖δ‖ / (s : ℝ)) ^ n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (div_nonneg (norm_nonneg _) s.coe_nonneg) n)
  intro f
  change ‖δ ^ n * hasseDerivative n f‖ ≤ (‖δ‖ / (s : ℝ)) ^ n * ‖f‖
  rw [div_pow]
  calc
    _ ≤ ‖δ‖ ^ n * ‖hasseDerivative n f‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le δ n) (norm_nonneg _))
    _ ≤ ‖δ‖ ^ n * (‖f‖ / (s : ℝ) ^ n) := by
      gcongr
      exact (le_div_iff₀ (pow_pos (NNReal.coe_pos.mpr (Fact.out : 0 < s)) n)).mpr
        (norm_hasseDerivative_mul_pow_le n f)
    _ = _ := by ring

private theorem summable_hasseSubstitutionTerm (δ : TateDisk K s) (hδ : ‖δ‖ < (s : ℝ)) :
    Summable (hasseSubstitutionTerm δ) :=
  (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) s.coe_nonneg)
    ((div_lt_one (NNReal.coe_pos.mpr (Fact.out : 0 < s))).mpr hδ)).of_norm_bounded _
      (norm_hasseSubstitutionTerm_le δ)

/-- A short affine root rotation equals the convergent Taylor sum in the
displacement from the identity. -/
theorem affineRootRotation_eq_tsum_hasseDerivative {ζ t : K} (hu : ‖ζ‖₊ = 1)
    (hst : s ≤ ‖t‖₊) (hc : ‖(ζ - 1) * t‖₊ < s) (f : TateDisk K s) :
    affineRootRotation hu hc.le f =
      ∑' n : ℕ, affineRootDisplacement ζ t ^ n * hasseDerivative n f := by
  let δ : TateDisk K s := affineRootDisplacement ζ t
  have hδ : ‖δ‖ < (s : ℝ) :=
    NNReal.coe_lt_coe.mpr ((nnnorm_affineRootDisplacement_le hst).trans_lt hc)
  let T : TateDisk K s →L[K] TateDisk K s := ∑' n, hasseSubstitutionTerm δ n
  have hT (g : TateDisk K s) : T g = ∑' n, δ ^ n * hasseDerivative n g :=
    (ContinuousLinearMap.apply K (TateDisk K s) g).map_tsum (summable_hasseSubstitutionTerm δ hδ)
  rw [← hT]
  induction f using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_affineRootRotation hu hc.le) T.continuous
  | ih P =>
      rw [hT, affineRootRotation_coe, tsum_eq_sum (s := Finset.range ((P : K[X]).natDegree + 1))]
      · let Q : K[X] := P
        let u : TateDisk K s := ofPolynomial Polynomial.X
        let φ : K →+* TateDisk K s := algebraMap K (TateDisk K s)
        have hEval (A : K[X]) : A.eval₂ φ u = ofPolynomial A := by
          change Polynomial.aeval u A = ofPolynomial A
          exact (Polynomial.eval_unique ofPolynomial A).symm
        have hAff : (affineRootCoordinate ζ t).eval₂ φ u = u + δ := by
          rw [hEval]
          simp only [affineRootCoordinate, δ, affineRootDisplacement, u, map_mul, map_add]
          simp only [map_sub, map_one]
          ring
        change ofPolynomial (Q.comp (affineRootCoordinate ζ t)) =
          ∑ n ∈ Finset.range (Q.natDegree + 1), δ ^ n * hasseDerivative n (P : TateDisk K s)
        rw [← hEval, Polynomial.eval₂_comp, hAff, eval₂_add_eq_sum_hasseDeriv]
        simp only [hEval, hasseDerivative_coe]
        rfl
      · intro n hn
        have hlt : (P : K[X]).natDegree < n := by
          simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
        rw [hasseDerivative_coe, Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt,
          UniformSpace.Completion.coe_zero, mul_zero]

end EValuesFactorization.TateDisk
