import EValuesFactorization.GenericReciprocalPullback
import EValuesFactorization.GenericGaussPointPinning
import EValuesFactorization.RationalPowerSeriesEvaluation
import EValuesFactorization.TateReciprocalInverse
import EValuesFactorization.CompletedGaussDerivative

/-! A tame reciprocal change of variable preserves the unit Gauss radius. -/

noncomputable section

open StrictEUnit Polynomial EValuesFactorization.TateDisk
open scoped PowerSeries Matrix NNReal ENNReal

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {d : ℕ}

private abbrev unitPos : (0 : ℝ≥0) < 1 := zero_lt_one

set_option maxHeartbeats 2600000 in
/-- A solution of the pulled-back system on a unit interior disk yields a
normalized solution of the original system on the same disk when the
reciprocal power is tame. -/
theorem le_generic_fundamental_radius_of_tame_reciprocal_inverse
    (p m : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hm : ¬ p ∣ m)
    (σ : RatFunc K →ₐ[K] RatFunc K)
    (hX : σ RatFunc.X = ((RatFunc.X : RatFunc K) ^ m)⁻¹)
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hChange : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) * σ (algebraMap K[X] (RatFunc K) T) =
      algebraMap K[X] (RatFunc K) S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) *
        σ (algebraMap K[X] (RatFunc K) (U i j)))
    {r : ℝ≥0} (hr : 0 < r) (hr₁ : r < 1)
    (hR : (r : ℝ≥0∞) < matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos S V)) :
    (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U) := by
  let E := CompletedGaussField K unitPos
  letI : NormedAlgebra ℚ_[p] E := completedGaussPadicNormedAlgebra p unitPos
  letI : Fact (0 < r) := ⟨hr⟩
  let e := algebraMap K[X] (RatFunc K)
  let t := CompletedGaussField.point (K := K) unitPos
  let c := (t ^ m)⁻¹
  have ht := CompletedGaussField.isGaussPoint (K := K) unitPos
  have hm₀ : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hc := (ht.pow_unit (Nat.pos_of_ne_zero hm₀)).inv_unit
  have htNorm : ‖t‖ = 1 := by
    have h := ht (X : K[X])
    rw [Polynomial.eval₂_X] at h
    have hN : gaussNNNorm 1 (X : K[X]) = 1 := by
      simp [gaussNNNorm, Polynomial.support_X one_ne_zero]
    rw [hN] at h
    exact congrArg NNReal.toReal h
  obtain ⟨a, ha, ha₀, hInverse⟩ := exists_tate_reciprocalPowerInverse p m hm hr₁ t htNorm
  obtain ⟨Y, hY₀, hY⟩ := exists_analytic_ordinaryPointFundamental_at_isGaussPoint ht S hS V hR
  let ξ := analyticPolynomialAt (K := K) (r := r) t
  let Φ := substitute a ha
  let τ := taylor (K := E) r
  let π := τ.comp Φ
  let Y' := π.mapMatrix Y
  let g := τ (algebraMap E (TateDisk E r) t + a)
  let z : E⟦X⟧ := PowerSeries.C E c + PowerSeries.X
  let D := PowerSeries.derivative E
  have hg : g = PowerSeries.C E t + τ a := by
    change τ (algebraMap E (TateDisk E r) t + a) = _
    rw [map_add, taylor_algebraMap]
  have hGc : PowerSeries.constantCoeff E g = t := by
    rw [hg, map_add, PowerSeries.constantCoeff_C, constantCoeff_taylor, ha₀, add_zero]
  have hgGauss : IsGaussPoint (K := K) 1 (PowerSeries.constantCoeff E g) := by
    rw [hGc]
    exact ht
  let ψ := evalRationalAtPowerSeries g hgGauss
  have hPX : ψ RatFunc.X = g := evalRationalAtPowerSeries_X g hgGauss
  have hSubC (u : E) : Φ (algebraMap E (TateDisk E r) u) = algebraMap E (TateDisk E r) u := by
    change substitute a ha ((show GaussPolynomial E r from Polynomial.C u) : TateDisk E r) = _
    rw [substitute_coe, Polynomial.aeval_C]
  have hSubX : Φ (coordinate r) = a := by
    change substitute a ha ((show GaussPolynomial E r from Polynomial.X) : TateDisk E r) = a
    rw [substitute_coe, Polynomial.aeval_X]
  have hMap : π.comp ξ = ψ.comp e := by
    apply Polynomial.ringHom_ext
    · intro u
      have hC : ξ (Polynomial.C u) = algebraMap E (TateDisk E r) (algebraMap K E u) := by
        change Polynomial.aeval _ ((Polynomial.C u).map (algebraMap K E)) = _
        rw [Polynomial.map_C, Polynomial.aeval_C]
      change τ (Φ (ξ (Polynomial.C u))) = ψ (e (Polynomial.C u))
      rw [hC, hSubC, taylor_algebraMap]
      exact ((evalRationalAtPowerSeries_algebraMap g hgGauss (Polynomial.C u)).trans
        (evalPolynomialAtPowerSeries_C g u)).symm
    · change τ (Φ (ξ X)) = ψ (e X)
      have hX' : ξ (X : K[X]) = algebraMap E (TateDisk E r) t + coordinate r := by
        change Polynomial.aeval _ ((Polynomial.X : K[X]).map (algebraMap K E)) = _
        rw [Polynomial.map_X, Polynomial.aeval_X]
      rw [hX', map_add, hSubC, hSubX, RatFunc.algebraMap_X, hPX]
  have hMap' (P : K[X]) : π (ξ P) = ψ (e P) := RingHom.congr_fun hMap P
  have hKummer : g ^ m * z = 1 := by
    have h := congrArg τ hInverse
    change τ ((algebraMap E (TateDisk E r) t + a) ^ m *
      (algebraMap E (TateDisk E r) c + coordinate r)) = τ 1 at h
    have hz : τ (algebraMap E (TateDisk E r) c + coordinate r) = z := by
      rw [map_add, taylor_algebraMap, taylor_coordinate]
    rw [map_mul, map_pow, map_one, hz] at h
    exact h
  have hgUnit : IsUnit g := hPX ▸ ((isUnit_iff_ne_zero.mpr RatFunc.X_ne_zero).map ψ)
  have hReciprocal : ψ (σ RatFunc.X) = z := by
    apply (hgUnit.pow m).mul_left_cancel
    rw [hKummer]
    have h := congrArg ψ (mul_inv_cancel₀ (pow_ne_zero m (RatFunc.X_ne_zero (K := K))))
    rw [map_mul, map_pow, map_one, ← hX, hPX] at h
    exact h
  let ζ := polynomialTaylorAt (K := K) c
  have hDown : (ψ.comp σ.toRingHom).comp e = ζ := by
    apply Polynomial.ringHom_ext
    · intro u
      have hC : σ (e (Polynomial.C u)) = e (Polynomial.C u) := by
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply, σ.commutes]
      change ψ (σ (e (Polynomial.C u))) = polynomialTaylorAt c (Polynomial.C u)
      rw [hC]
      have h := (evalRationalAtPowerSeries_algebraMap g hgGauss (Polynomial.C u)).trans
        (evalPolynomialAtPowerSeries_C g u)
      rw [h]
      change PowerSeries.C E (algebraMap K E u) = ↑(Polynomial.taylor c ((Polynomial.C u).map (algebraMap K E)))
      rw [Polynomial.map_C, Polynomial.taylor_C, Polynomial.coe_C]
    · change ψ (σ (e X)) = ↑(Polynomial.taylor c ((Polynomial.X : K[X]).map (algebraMap K E)))
      rw [RatFunc.algebraMap_X, hReciprocal, Polynomial.map_X, Polynomial.taylor_X,
        Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
      exact add_comm _ _
  have hDown' (P : K[X]) : ψ (σ (e P)) = ζ P := RingHom.congr_fun hDown P
  have hDz : D z = 1 := by
    change PowerSeries.derivative E (PowerSeries.C E c + PowerSeries.X) = 1
    rw [map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add]
  have hDInverse : ψ (stage14_rationalOrdinaryDerivation (σ RatFunc.X)) * D g = 1 := by
    have hIdentity := congrArg ψ (rationalOrdinaryDerivation_reciprocalPower_mul_X (F := K)
      m (Nat.pos_of_ne_zero hm₀))
    rw [map_mul, map_mul, map_neg, map_natCast, ← hX, hPX, hReciprocal] at hIdentity
    have hKernel := congrArg D hKummer
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, hDz, mul_one, Derivation.map_one_eq_zero] at hKernel
    apply (hgUnit.pow m).mul_left_cancel
    have hPow : g ^ m = g * g ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm₀))]
    calc
      _ = (g * ψ (stage14_rationalOrdinaryDerivation (σ RatFunc.X))) * g ^ (m - 1) * D g := by
        nth_rw 1 [hPow]
        ac_rfl
      _ = g ^ m * 1 := by
        rw [hIdentity]
        linear_combination -hKernel
  have hChain (u : TateDisk E r) : D (π u) = π (derivative u) * D g := by
    have hBase : D g = τ (derivative a) := by
      rw [hg]
      change PowerSeries.derivative E (PowerSeries.C E t + τ a) = τ (derivative a)
      rw [map_add, PowerSeries.derivative_C, zero_add, taylor_derivative]
    change PowerSeries.derivative E (τ (Φ u)) = τ (Φ (derivative u)) * D g
    rw [← taylor_derivative, derivative_substitute, map_mul, ← hBase]
  have hY'₀ : (PowerSeries.constantCoeff E).mapMatrix Y' = 1 := by
    rw [← hY₀]
    ext i j : 1
    change PowerSeries.constantCoeff E (τ (Φ (Y i j))) = evalAtZero r (Y i j)
    rw [constantCoeff_taylor, evalAtZero_substitute a ha ha₀]
  have hLocal (i j : Fin d) : ψ (e S) * D (Y' i j) =
      (∑ k, ψ (e (V i k)) * Y' k j) * D g := by
    have h := congrArg (fun Q : Matrix (Fin d) (Fin d) (TateDisk E r) => π (Q i j)) hY
    change π (ξ S * derivative (Y i j)) = π ((ξ.mapMatrix V * Y) i j) at h
    simp only [map_mul, Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum, hMap'] at h
    change ψ (e S) * D (π (Y i j)) = _
    rw [hChain, ← mul_assoc, h]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    change π (ξ (V i k)) * π (Y k j) = ψ (e (V i k)) * π (Y k j)
    rw [hMap']
  have hS' : e S ≠ 0 := by
    change algebraMap K[X] (RatFunc K) S ≠ 0
    simpa only [map_zero] using (RatFunc.algebraMap_injective K).ne hS
  have hSUnit : IsUnit (ψ (e S)) := (isUnit_iff_ne_zero.mpr hS').map ψ
  have hZ : ζ T • formalMatrixDerivative Y' = ζ.mapMatrix U * Y' := by
    ext i j : 1
    change ζ T * D (Y' i j) = ∑ k, ζ (U i k) * Y' k j
    apply hSUnit.mul_left_cancel
    rw [mul_left_comm (ψ (e S)) (ζ T), hLocal, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := congrArg ψ (hChange i k)
    change ψ (e (V i k) * σ (e T)) =
      ψ (e S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) * σ (e (U i k))) at h
    rw [map_mul, map_mul, map_mul, hDown', hDown'] at h
    calc
      _ = (ψ (e (V i k)) * ζ T) * D g * Y' k j := by ac_rfl
      _ = (ψ (e S) * (ψ (stage14_rationalOrdinaryDerivation (σ RatFunc.X)) * D g)) *
          ζ (U i k) * Y' k j := by rw [h]; ring
      _ = _ := by rw [hDInverse, mul_one, mul_assoc]
  have hRadius : (r : ℝ≥0∞) ≤ matrixPowerSeriesRadius Y' := by
    have hMapY : Y' = (taylor (K := E) r).mapMatrix (Φ.mapMatrix Y) := Matrix.ext fun i j => rfl
    rw [hMapY]
    exact le_matrixPowerSeriesRadius_taylorMapMatrix (K := E) (r := r) (Φ.mapMatrix Y)
  exact hRadius.trans
    (le_gaussPointFundamentalMatrix_radius_of_normalized_solution unitPos hc T hT U Y' hY'₀ hZ)

omit [CharZero K] in
private theorem gaussPointMatrixCappedRadius_zero_eq (T : K[X]) (U : Matrix (Fin d) (Fin d) K[X]) :
    gaussPointMatrixCappedRadius T U 0 =
      min 1 (matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U)) := by
  have hRadius (r : ℝ≥0) (hr : 0 < r) (he : r = 1) :
      matrixPowerSeriesRadius (gaussPointFundamentalMatrix hr T U) =
        matrixPowerSeriesRadius (gaussPointFundamentalMatrix unitPos T U) := by subst r; rfl
  unfold gaussPointMatrixCappedRadius
  exact congrArg₂ min (by rw [Real.exp_zero, ENNReal.ofReal_one])
    (hRadius _ _ (by rw [Real.exp_zero, Real.toNNReal_one]))

/-- In the tame case the generic radius of a reciprocal pullback cannot
exceed the original generic radius. -/
theorem gaussPointMatrixCappedRadius_ge_of_tame_reciprocalPowerPullback
    (p m : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (hm : ¬ p ∣ m)
    (σ : RatFunc K →ₐ[K] RatFunc K)
    (hX : σ RatFunc.X = ((RatFunc.X : RatFunc K) ^ m)⁻¹)
    (T S : K[X]) (hT : T ≠ 0) (hS : S ≠ 0) (U V : Matrix (Fin d) (Fin d) K[X])
    (hChange : ∀ i j, algebraMap K[X] (RatFunc K) (V i j) * σ (algebraMap K[X] (RatFunc K) T) =
      algebraMap K[X] (RatFunc K) S * stage14_rationalOrdinaryDerivation (σ RatFunc.X) *
        σ (algebraMap K[X] (RatFunc K) (U i j))) :
    gaussPointMatrixCappedRadius S V 0 ≤ gaussPointMatrixCappedRadius T U 0 := by
  rw [gaussPointMatrixCappedRadius_zero_eq, gaussPointMatrixCappedRadius_zero_eq]
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  obtain ⟨hr₁, hrR⟩ := lt_min_iff.mp hr
  by_cases hr₀ : r = 0
  · simp [hr₀]
  refine le_min hr₁.le ?_
  exact le_generic_fundamental_radius_of_tame_reciprocal_inverse p m hm σ hX T S hT hS U V hChange
    (pos_iff_ne_zero.mpr hr₀) (ENNReal.coe_lt_coe.mp hr₁) hrR

end EValuesFactorization
