import EValuesFactorization.GaussNorm
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The Gauss norm on the rational function field at an arbitrary positive radius. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

section Normed

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ≥0}

private def gaussPolynomialMulHom (hr : 0 < r) : K[X] →*₀ ℝ≥0 where
  toFun := gaussNNNorm r
  map_zero' := gaussNNNorm_zero r
  map_one' := by rw [← map_one (Polynomial.C : K →+* K[X]), gaussNNNorm_C, nnnorm_one]
  map_mul' := gaussNNNorm_mul hr

private theorem gaussPolynomialMulHom_isUnit (hr : 0 < r) (P : nonZeroDivisors K[X]) :
    IsUnit (gaussPolynomialMulHom hr (P : K[X])) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact nonZeroDivisors.ne_zero P.property (eq_zero_of_gaussNNNorm_eq_zero hr h)

/-- The multiplicative extension of the weighted polynomial Gauss norm to rational functions. -/
def gaussRationalNNNorm (hr : 0 < r) : RatFunc K →*₀ ℝ≥0 :=
  (IsLocalization.toLocalizationWithZeroMap (nonZeroDivisors K[X]) (RatFunc K)).lift
    (gaussPolynomialMulHom hr) (gaussPolynomialMulHom_isUnit hr)

@[simp] theorem gaussRationalNNNorm_algebraMap (hr : 0 < r) (P : K[X]) :
    gaussRationalNNNorm hr (algebraMap K[X] (RatFunc K) P) = gaussNNNorm r P :=
  Submonoid.LocalizationMap.lift_eq
    (IsLocalization.toLocalizationWithZeroMap (nonZeroDivisors K[X]) (RatFunc K)).toLocalizationMap
    (gaussPolynomialMulHom_isUnit hr) P

theorem gaussRationalNNNorm_add_le_max (hr : 0 < r) (f g : RatFunc K) :
    gaussRationalNNNorm hr (f + g) ≤
      max (gaussRationalNNNorm hr f) (gaussRationalNNNorm hr g) := by
  let F : RatFunc K →*₀ ℝ≥0 := gaussRationalNNNorm hr
  let M := algebraMap K[X] (RatFunc K)
  obtain ⟨P, Q, hQ, hF⟩ := IsFractionRing.div_surjective (A := K[X]) f
  obtain ⟨A, B, hB, hG⟩ := IsFractionRing.div_surjective (A := K[X]) g
  have hQ₀ : M Q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  have hB₀ : M B ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hB
  have hFD : M (Q * B) * f = M (B * P) := by
    rw [← hF, map_mul, map_mul]
    change (M Q * M B) * (M P / M Q) = M B * M P
    rw [mul_comm (M Q) (M B), mul_assoc, mul_div_cancel₀ _ hQ₀]
  have hGD : M (Q * B) * g = M (Q * A) := by
    rw [← hG, map_mul, map_mul]
    change (M Q * M B) * (M A / M B) = M Q * M A
    rw [mul_assoc, mul_div_cancel₀ _ hB₀]
  have hD₀ : 0 < F (M (Q * B)) := by
    apply pos_iff_ne_zero.mpr
    apply (map_ne_zero F).mpr
    rw [map_mul]
    exact mul_ne_zero hQ₀ hB₀
  change F (f + g) ≤ max (F f) (F g)
  apply le_of_mul_le_mul_left _ hD₀
  rw [← map_mul, mul_add, hFD, hGD, ← M.map_add, mul_max_of_nonneg _ _ (zero_le _),
    ← map_mul, ← map_mul, hFD, hGD]
  change F (M (B * P + Q * A)) ≤ max (F (M (B * P))) (F (M (Q * A)))
  exact (by simpa only [F, M, gaussRationalNNNorm_algebraMap] using
    gaussNNNorm_add_le_max r (B * P) (Q * A))

/-- The weighted Gauss absolute value on `K(X)`. -/
def gaussRationalAbsoluteValue (hr : 0 < r) : AbsoluteValue (RatFunc K) ℝ where
  toFun f := gaussRationalNNNorm hr f
  map_mul' f g := by rw [map_mul, NNReal.coe_mul]
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' f := by
    rw [NNReal.coe_eq_zero]
    exact not_iff_not.mp (map_ne_zero (gaussRationalNNNorm hr) (a := f))
  add_le' f g := by
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    exact (gaussRationalNNNorm_add_le_max hr f g).trans (max_le le_self_add le_add_self)

/-- The rational field carrying the Gauss norm at the selected radius. -/
def GaussRationalField (K : Type*) [NormedField K] [IsUltrametricDist K]
    {r : ℝ≥0} (hr : 0 < r) : Type _ :=
  WithAbs (gaussRationalAbsoluteValue (K := K) hr)

namespace GaussRationalField

instance (hr : 0 < r) : Field (GaussRationalField K hr) :=
  inferInstanceAs (Field (WithAbs (gaussRationalAbsoluteValue (K := K) hr)))

instance (hr : 0 < r) : NormedField (GaussRationalField K hr) :=
  inferInstanceAs (NormedField (WithAbs (gaussRationalAbsoluteValue (K := K) hr)))

instance (hr : 0 < r) : Algebra K (GaussRationalField K hr) :=
  inferInstanceAs (Algebra K (WithAbs (gaussRationalAbsoluteValue (K := K) hr)))

instance (hr : 0 < r) : IsUltrametricDist (GaussRationalField K hr) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => by
    change (gaussRationalNNNorm hr (f + g : RatFunc K) : ℝ) ≤
      max (gaussRationalNNNorm hr (f : RatFunc K) : ℝ) (gaussRationalNNNorm hr (g : RatFunc K) : ℝ)
    exact_mod_cast gaussRationalNNNorm_add_le_max hr (f : RatFunc K) (g : RatFunc K)

/-- The Gauss point is the class of the coordinate `X` in the normed rational field. -/
def point (hr : 0 < r) : GaussRationalField K hr := RatFunc.X

theorem nnnorm_eval₂_point (hr : 0 < r) (P : K[X]) :
    ‖P.eval₂ (algebraMap K (GaussRationalField K hr)) (point hr)‖₊ = gaussNNNorm r P := by
  have hEval : P.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K) =
      algebraMap K[X] (RatFunc K) P := by
    rw [← RatFunc.algebraMap_X]
    change P.eval₂ (algebraMap K (RatFunc K))
      ((IsScalarTower.toAlgHom K K[X] (RatFunc K)) X) = _
    exact Polynomial.eval₂_algebraMap_X P (IsScalarTower.toAlgHom K K[X] (RatFunc K))
  change gaussRationalNNNorm hr (P.eval₂ (algebraMap K (RatFunc K)) RatFunc.X) = gaussNNNorm r P
  rw [hEval, gaussRationalNNNorm_algebraMap]

end GaussRationalField
end Normed

namespace GaussRationalField

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ≥0}

instance (hr : 0 < r) : NontriviallyNormedField (GaussRationalField K hr) where
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_nnnorm K
    refine ⟨algebraMap K (GaussRationalField K hr) x, ?_⟩
    have h := nnnorm_eval₂_point hr (Polynomial.C x)
    rw [Polynomial.eval₂_C, gaussNNNorm_C] at h
    have hlt : 1 < ‖algebraMap K (GaussRationalField K hr) x‖₊ := by rw [h]; exact hx
    exact_mod_cast hlt

end GaussRationalField

end EValuesFactorization
