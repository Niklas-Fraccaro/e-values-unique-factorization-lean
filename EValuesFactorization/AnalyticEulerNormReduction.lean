import EValuesFactorization.TateMeromorphicEulerBound
import EValuesFactorization.TateEulerFallingConnection
import FundamentalMatrixConstants

/-! A meromorphic gauge factorization produces an analytic connection of bounded Gauss norm. -/

noncomputable section

open StrictEUnit
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {d : ℕ}

/-- The origin Euler derivation on the meromorphic function field. -/
def meromorphicEuler (f : Meromorphic K r) : Meromorphic K r :=
  meromorphicX * meromorphicDerivation f

private theorem meromorphicEuler_matrix_mul (A B : Matrix (Fin d) (Fin d) (Meromorphic K r)) :
    (A * B).map meromorphicEuler = A.map meromorphicEuler * B + A * B.map meromorphicEuler := by
  let D : Derivation K (Meromorphic K r) (Meromorphic K r) :=
    meromorphicX (K := K) (r := r) • meromorphicDerivation
  have h (C : Matrix (Fin d) (Fin d) (Meromorphic K r)) :
      matrixDerivative D C = C.map meromorphicEuler := by
    ext i j : 1
    change D (C i j) = meromorphicX * meromorphicDerivation (C i j)
    rw [show D = meromorphicX • meromorphicDerivation from rfl, Derivation.smul_apply, smul_eq_mul]
  simpa only [h] using matrixDerivative_mul D A B

private theorem meromorphicEuler_algebraMap (f : TateDisk K r) :
    meromorphicEuler (algebraMap (TateDisk K r) (Meromorphic K r) f) =
      algebraMap (TateDisk K r) (Meromorphic K r) (euler f) := by
  change meromorphicX * meromorphicDerivation (algebraMap (TateDisk K r) (Meromorphic K r) f) =
    algebraMap (TateDisk K r) (Meromorphic K r) (coordinate r * derivative f)
  rw [meromorphicDerivation_algebraMap, map_mul]
  rfl

set_option maxHeartbeats 2100000 in
/-- If a meromorphic transport is factored as an analytic unit times an
integral meromorphic matrix with integral inverse, its bounded connection
can be transported back to an analytic connection with the same bound. -/
theorem exists_analyticEuler_norm_bound_of_factorized_gauge
    (hs : s ≤ r) (ht : IsGaussPoint (K := K) s t)
    (A : Matrix (Fin d) (Fin d) (TateDisk K r))
    (B : Matrix (Fin d) (Fin d) (Meromorphic K r))
    (H L : (Matrix (Fin d) (Fin d) (Meromorphic K r))ˣ)
    (U : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (hFactor : (H : Matrix (Fin d) (Fin d) (Meromorphic K r)) =
      (algebraMap (TateDisk K r) (Meromorphic K r)).mapMatrix
        (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * (L : Matrix (Fin d) (Fin d) (Meromorphic K r)))
    (hH : (H : Matrix (Fin d) (Fin d) (Meromorphic K r)).map meromorphicEuler +
        (H : Matrix (Fin d) (Fin d) (Meromorphic K r)) * B =
      (algebraMap (TateDisk K r) (Meromorphic K r)).mapMatrix A *
        (H : Matrix (Fin d) (Fin d) (Meromorphic K r)))
    {c : ℝ} (hc : 1 ≤ c)
    (hB : ∀ i j, ‖evalMeromorphicAtGauss hs ht (B i j)‖ ≤ c)
    (hL : ∀ i j, ‖evalMeromorphicAtGauss hs ht ((L : Matrix (Fin d) (Fin d) (Meromorphic K r)) i j)‖ ≤ 1)
    (hLi : ∀ i j, ‖evalMeromorphicAtGauss hs ht ((↑L⁻¹ : Matrix (Fin d) (Fin d) (Meromorphic K r)) i j)‖ ≤ 1) :
    ∃ F : Matrix (Fin d) (Fin d) (TateDisk K r),
      (U : Matrix (Fin d) (Fin d) (TateDisk K r)).map euler +
        (U : Matrix (Fin d) (Fin d) (TateDisk K r)) * F =
          A * (U : Matrix (Fin d) (Fin d) (TateDisk K r)) ∧
      ∀ i j, ‖restrict hs (F i j)‖ ≤ c := by
  let e := evalMeromorphicAtGauss hs ht
  let ι := algebraMap (TateDisk K r) (Meromorphic K r)
  let P : Matrix (Fin d) (Fin d) (TateDisk K r) := U
  let Q : Matrix (Fin d) (Fin d) (TateDisk K r) := ↑U⁻¹
  let F := Q * (A * P - P.map euler)
  let V : Matrix (Fin d) (Fin d) (Meromorphic K r) := L
  let W : Matrix (Fin d) (Fin d) (Meromorphic K r) := ↑L⁻¹
  let J := ι.mapMatrix P
  have hPF : P * F = A * P - P.map euler := by
    change P * (Q * (A * P - P.map euler)) = _
    rw [← mul_assoc, show P * Q = 1 from U.mul_inv, one_mul]
  have hGauge : P.map euler + P * F = A * P := by
    rw [hPF, ← add_sub_assoc, add_sub_cancel_left]
  have hMappedD : ι.mapMatrix (P.map euler) = J.map meromorphicEuler := by
    ext i j : 1
    exact (meromorphicEuler_algebraMap (P i j)).symm
  have hE : J.map meromorphicEuler + J * ι.mapMatrix F = ι.mapMatrix A * J := by
    change J.map meromorphicEuler + ι.mapMatrix P * ι.mapMatrix F = ι.mapMatrix A * ι.mapMatrix P
    rw [← hMappedD, ← map_mul, ← map_mul, ← map_add, hGauge]
  rw [hFactor, meromorphicEuler_matrix_mul] at hH
  change J.map meromorphicEuler * V + J * V.map meromorphicEuler + (J * V) * B =
    ι.mapMatrix A * (J * V) at hH
  have hJF : J * (V.map meromorphicEuler + V * B) = J * (ι.mapMatrix F * V) := by
    have h : J.map meromorphicEuler * V + J * (V.map meromorphicEuler + V * B) =
        (ι.mapMatrix A * J) * V := by
      rw [mul_add, ← mul_assoc J V B, ← add_assoc, mul_assoc (ι.mapMatrix A) J V]
      exact hH
    rw [← hE, add_mul, mul_assoc J (ι.mapMatrix F) V] at h
    exact add_left_cancel h
  have hUnit : IsUnit J := U.isUnit.map ι.mapMatrix
  have hF : ι.mapMatrix F = (V.map meromorphicEuler + V * B) * W := by
    have h := hUnit.mul_left_cancel hJF
    rw [h, mul_assoc, show V * W = 1 from L.mul_inv, mul_one]
  let bounded (b : ℝ) (C : Matrix (Fin d) (Fin d) (Meromorphic K r)) := ∀ i j, ‖e (C i j)‖ ≤ b
  have hAdd {b : ℝ} (C D : Matrix (Fin d) (Fin d) (Meromorphic K r))
      (hC : bounded b C) (hD : bounded b D) : bounded b (C + D) := by
    intro i j
    rw [Matrix.add_apply, e.map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hC i j) (hD i j))
  have hMul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (C D : Matrix (Fin d) (Fin d) (Meromorphic K r))
      (hC : bounded a C) (hD : bounded b D) : bounded (a * b) (C * D) := by
    intro i j
    rw [Matrix.mul_apply, map_sum e]
    have hEntry (k : Fin d) : ‖e (C i k * D k j)‖ ≤ a * b := by
      rw [e.map_mul, _root_.norm_mul]
      exact mul_le_mul (hC i k) (hD k j) (norm_nonneg _) ha
    have hSum (S : Finset (Fin d)) : ‖∑ k ∈ S, e (C i k * D k j)‖ ≤ a * b := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty, map_zero, norm_zero] using mul_nonneg ha hb
      | @insert k S hk ih =>
          rw [Finset.sum_insert hk]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hEntry k) ih)
    exact hSum Finset.univ
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hDeriv : bounded c (V.map meromorphicEuler) := fun i j =>
    (norm_evalMeromorphicAtGauss_euler_le hs ht (V i j)).trans ((hL i j).trans hc)
  have hVB : bounded c (V * B) := by
    simpa only [one_mul] using hMul zero_le_one hc₀ V B hL hB
  have hFNorm : bounded c (ι.mapMatrix F) := by
    rw [hF]
    simpa only [mul_one] using hMul hc₀ zero_le_one _ W (hAdd _ _ hDeriv hVB) hLi
  refine ⟨F, hGauge, fun i j => ?_⟩
  rw [← norm_evalMeromorphicAtGauss_algebraMap hs ht]
  exact hFNorm i j

end EValuesFactorization.TateDisk
