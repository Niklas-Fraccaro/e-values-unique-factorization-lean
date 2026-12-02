import EValuesFactorization.VisibleTateEulerRadius
import OrdinaryPointFundamentalCoefficients

/-! Independence of normalized Tate-system radii from the field realizing the Gauss point. -/

noncomputable section

open StrictEUnit
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization

namespace TateDisk

variable {K E F : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {u : F} {d : ℕ}

/-- Evaluation at the Gauss point extends from analytic functions to fractions. -/
def evalMeromorphicAtGauss (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t) : Meromorphic K r →+* E :=
  (PowerSeries.constantCoeff E).comp (meromorphicTaylorAtGauss hsr ht)

theorem norm_evalMeromorphicAtGauss_algebraMap (hsr : s ≤ r) (ht : IsGaussPoint (K := K) s t)
    (f : TateDisk K r) :
    ‖evalMeromorphicAtGauss hsr ht (algebraMap (TateDisk K r) (Meromorphic K r) f)‖ = ‖restrict hsr f‖ := by
  change ‖PowerSeries.constantCoeff E (meromorphicTaylorAtGauss hsr ht
    (algebraMap (TateDisk K r) (Meromorphic K r) f))‖ = _
  rw [meromorphicTaylorAtGauss_algebraMap, norm_constantCoeff_restrictedTaylorAtGauss]

/-- The norm of the evaluated fraction is independent of the Gauss target. -/
theorem norm_evalMeromorphicAtGauss_eq_of_targets (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (hu : IsGaussPoint (K := K) s u) (f : Meromorphic K r) :
    ‖evalMeromorphicAtGauss hsr ht f‖ = ‖evalMeromorphicAtGauss hsr hu f‖ := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk K r) f
  simp only [map_div₀, norm_div, norm_evalMeromorphicAtGauss_algebraMap]

variable [CharZero E]

/-- The normalized formal solution coefficients are evaluations of the
meromorphic connection sequence divided by the factorial in the source field. -/
theorem coeff_formalFundamentalMatrix_meromorphicTaylorAtGauss (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (A : Matrix (Fin d) (Fin d) (Meromorphic K r))
    (n : ℕ) (i j : Fin d) :
    PowerSeries.coeff E n (formalFundamentalMatrix ((meromorphicTaylorAtGauss hsr ht).mapMatrix A) i j) =
      evalMeromorphicAtGauss hsr ht
        (matrixConnectionSequence meromorphicDerivation A n i j / (n.factorial : Meromorphic K r)) := by
  let τ : Meromorphic K r →+* E⟦X⟧ := meromorphicTaylorAtGauss hsr ht
  let ev : Meromorphic K r →+* E := evalMeromorphicAtGauss hsr ht
  let δ : Derivation K (Meromorphic K r) (Meromorphic K r) := meromorphicDerivation
  let Δ := PowerSeries.derivative E
  let D : Matrix (Fin d) (Fin d) E⟦X⟧ →ₗ[E] Matrix (Fin d) (Fin d) E⟦X⟧ := matrixDerivative Δ
  let W := formalFundamentalMatrix (τ.mapMatrix A)
  let C : Matrix (Fin d) (Fin d) E⟦X⟧ →+* Matrix (Fin d) (Fin d) E :=
    (PowerSeries.constantCoeff E).mapMatrix
  have hW : D W = τ.mapMatrix A * W := formalFundamentalMatrix_derivative _
  have hW₀ : C W = 1 := formalFundamentalMatrix_constantCoeff _
  have hComm (B : Matrix (Fin d) (Fin d) (Meromorphic K r)) : D (τ.mapMatrix B) = τ.mapMatrix (B.map δ) := by
    apply Matrix.ext
    intro a b
    exact derivative_meromorphicTaylorAtGauss hsr ht (B a b)
  have hIter (m : ℕ) : W.map ((Δ : E⟦X⟧ → E⟦X⟧)^[m]) =
      τ.mapMatrix (matrixConnectionSequence δ A m) * W := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero, Matrix.map_id, matrixConnectionSequence, map_one, one_mul]
    | succ m ih =>
      have hStep : W.map ((Δ : E⟦X⟧ → E⟦X⟧)^[m + 1]) = D (W.map ((Δ : E⟦X⟧ → E⟦X⟧)^[m])) :=
        Matrix.ext fun a b => Function.iterate_succ_apply' (f := (Δ : E⟦X⟧ → E⟦X⟧)) m (W a b)
      rw [hStep, ih]
      let B := matrixConnectionSequence δ A m
      have hProd : D (τ.mapMatrix B * W) = D (τ.mapMatrix B) * W + τ.mapMatrix B * D W :=
        matrixDerivative_mul Δ (τ.mapMatrix B) W
      rw [hProd, hComm, hW, ← mul_assoc, ← add_mul, ← map_mul, ← map_add]
      rfl
  have hEntry := congrArg (fun M : Matrix (Fin d) (Fin d) E⟦X⟧ => (C M) i j) (hIter n)
  change (C (W.map ((Δ : E⟦X⟧ → E⟦X⟧)^[n]))) i j =
    (C (τ.mapMatrix (matrixConnectionSequence δ A n) * W)) i j at hEntry
  rw [C.map_mul, hW₀, mul_one] at hEntry
  change PowerSeries.constantCoeff E (Δ^[n] (W i j)) = ev (matrixConnectionSequence δ A n i j) at hEntry
  rw [ordinaryPoint_iterate_derivative_constantCoeff] at hEntry
  change PowerSeries.coeff E n (W i j) = ev (matrixConnectionSequence δ A n i j / (n.factorial : Meromorphic K r))
  rw [map_div₀, map_natCast]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mpr hEntry

end TateDisk

private theorem powerSeriesRadius_eq_of_norm_coeff_eq {E F : Type*}
    [NontriviallyNormedField E] [NontriviallyNormedField F] (f : E⟦X⟧) (g : F⟦X⟧)
    (h : ∀ n : ℕ, ‖PowerSeries.coeff E n f‖ = ‖PowerSeries.coeff F n g‖) :
    powerSeriesRadius f = powerSeriesRadius g := by
  change (FormalMultilinearSeries.ofScalars E (fun n => PowerSeries.coeff E n f)).radius =
    (FormalMultilinearSeries.ofScalars F (fun n => PowerSeries.coeff F n g)).radius
  unfold FormalMultilinearSeries.radius
  simp only [FormalMultilinearSeries.ofScalars_norm, h]

namespace TateDisk

variable {K E F : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra K F] [CharZero F]
  {r s : ℝ≥0} [Fact (0 < r)] [Fact (0 < s)] {t : E} {u : F} {d : ℕ}

/-- An ordinary meromorphic system has the same normalized Gauss radius in
any two fields realizing the same Gauss radius. -/
theorem meromorphicGaussCappedRadius_eq_of_targets (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (hu : IsGaussPoint (K := K) s u)
    (A : Matrix (Fin d) (Fin d) (Meromorphic K r)) :
    meromorphicGaussCappedRadius hsr ht A = meromorphicGaussCappedRadius hsr hu A := by
  unfold meromorphicGaussCappedRadius
  apply congrArg (min (s : ℝ≥0∞))
  unfold matrixPowerSeriesRadius
  refine congrArg iInf (funext fun i => congrArg iInf (funext fun j => ?_))
  apply powerSeriesRadius_eq_of_norm_coeff_eq
  intro n
  rw [coeff_formalFundamentalMatrix_meromorphicTaylorAtGauss hsr ht,
    coeff_formalFundamentalMatrix_meromorphicTaylorAtGauss hsr hu]
  exact norm_evalMeromorphicAtGauss_eq_of_targets hsr ht hu _

/-- The capped radius of an analytic Euler matrix is independent of the
Gauss target for a shared radius of restriction. -/
theorem analyticEulerGaussCappedRadius_eq_of_targets (hsr : s ≤ r)
    (ht : IsGaussPoint (K := K) s t) (hu : IsGaussPoint (K := K) s u)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r)) :
    min (s : ℝ≥0∞) (matrixPowerSeriesRadius
      (localEulerFundamentalMatrix t ((restrictedTaylorAtGauss hsr ht).mapMatrix G))) =
    min (s : ℝ≥0∞) (matrixPowerSeriesRadius
      (localEulerFundamentalMatrix u ((restrictedTaylorAtGauss hsr hu).mapMatrix G))) := by
  rw [← meromorphicGaussCappedRadius_analyticEulerOrdinaryMatrix hsr ht G,
    ← meromorphicGaussCappedRadius_analyticEulerOrdinaryMatrix hsr hu G]
  exact meromorphicGaussCappedRadius_eq_of_targets hsr ht hu _

end TateDisk

open TateDisk

/-- Evaluation of the restricted unit-disk Euler matrix in any Gauss target
computes the canonical radius used by the visible slope theorem. -/
theorem unitDiskAnalyticEulerCappedRadius_eq_at_gaussPoint
    {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
    [Fact (0 < (1 : ℝ≥0))] {d : ℕ} (x : ℝ) {t : E}
    (ht : IsGaussPoint (K := K) (unitDiskGaussRadius x) t) (G : Matrix (Fin d) (Fin d) (TateDisk K 1)) :
    let s := unitDiskGaussRadius x
    letI : Fact (0 < s) := ⟨unitDiskGaussRadius_pos x⟩
    unitDiskAnalyticEulerCappedRadius G x = min (s : ℝ≥0∞) (matrixPowerSeriesRadius
      (localEulerFundamentalMatrix t ((restrictedTaylorAtGauss (unitDiskGaussRadius_le_one x) ht).mapMatrix G))) := by
  let s := unitDiskGaussRadius x
  let hs : 0 < s := unitDiskGaussRadius_pos x
  letI : Fact (0 < s) := ⟨hs⟩
  let F := CompletedGaussField K hs
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact analyticEulerGaussCappedRadius_eq_of_targets (unitDiskGaussRadius_le_one x)
    (CompletedGaussField.isGaussPoint hs) ht G

end EValuesFactorization
