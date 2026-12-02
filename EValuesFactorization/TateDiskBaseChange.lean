import EValuesFactorization.GaussDiskTranslation
import EValuesFactorization.TateDiskRestriction

/-! Isometric extension of the coefficient field on a fixed Tate disk. -/

noncomputable section

open Polynomial
open scoped NNReal PowerSeries PowerSeries.WithPiTopology

namespace EValuesFactorization

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L]

@[simp] theorem gaussNNNorm_map_algebraMap (r : ℝ≥0) (P : K[X]) :
    gaussNNNorm r (P.map (algebraMap K L)) = gaussNNNorm r P := by
  simp only [gaussNNNorm, Polynomial.support_map_of_injective P (algebraMap K L).injective,
    Polynomial.coeff_map, nnnorm_algebraMap']

namespace TateDisk

open UniformSpace.Completion

variable [IsUltrametricDist K] [IsUltrametricDist L] (r : ℝ≥0) [Fact (0 < r)]

private def mapCoefficientPolynomial : GaussPolynomial K r →+* GaussPolynomial L r :=
  Polynomial.mapRingHom (algebraMap K L)

private theorem isometry_mapCoefficientPolynomial : Isometry (mapCoefficientPolynomial (K := K) (L := L) r) := by
  apply Isometry.of_dist_eq
  intro P Q
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  change (gaussNNNorm r (((P - Q : GaussPolynomial K r) : K[X]).map (algebraMap K L)) : ℝ) = _
  rw [gaussNNNorm_map_algebraMap]
  rfl

/-- Extend the scalar field of all coefficients in the completed Tate algebra. -/
def mapCoefficients : TateDisk K r →+* TateDisk L r :=
  mapRingHom (mapCoefficientPolynomial r) (isometry_mapCoefficientPolynomial (K := K) (L := L) r).continuous

theorem isometry_mapCoefficients : Isometry (mapCoefficients (K := K) (L := L) r) :=
  (isometry_mapCoefficientPolynomial (K := K) (L := L) r).completion_map

@[simp] theorem mapCoefficients_coe (P : GaussPolynomial K r) :
    mapCoefficients r (P : TateDisk K r) =
      (↑(show GaussPolynomial L r from (P : K[X]).map (algebraMap K L)) : TateDisk L r) :=
  UniformSpace.Completion.map_coe
    (isometry_mapCoefficientPolynomial (K := K) (L := L) r).uniformContinuous P

theorem mapCoefficients_restrict {s : ℝ≥0} [Fact (0 < s)] (hs : s ≤ r) (f : TateDisk K r) :
    mapCoefficients (K := K) (L := L) s (restrict hs f) =
      restrict hs (mapCoefficients r f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((isometry_mapCoefficients s).continuous.comp (continuous_restrict hs))
      ((continuous_restrict hs).comp (isometry_mapCoefficients r).continuous)
  | ih P => simp only [mapCoefficients_coe, restrict_coe]

variable [CompleteSpace K] [CompleteSpace L]

theorem taylor_mapCoefficients (f : TateDisk K r) :
    taylor r (mapCoefficients (K := K) (L := L) r f) =
      PowerSeries.map (algebraMap K L) (taylor r f) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((PowerSeries.WithPiTopology.continuous_coeff L n).comp
        ((continuous_taylor r).comp (isometry_mapCoefficients r).continuous))
      ((algebraMap_isometry K L).continuous.comp
        ((PowerSeries.WithPiTopology.continuous_coeff K n).comp (continuous_taylor r)))
  | ih P => simp only [mapCoefficients_coe, coeff_taylor_coe, Polynomial.coeff_map]

end TateDisk

section GaussPoint

variable {E : Type*} [NontriviallyNormedField E] [Algebra K E] [Algebra L E]
  {r : ℝ≥0} {t : E}

theorem IsGaussPoint.restrict_coefficients_of_algebraMap_eq
    (hMap : algebraMap K E = (algebraMap L E).comp (algebraMap K L))
    (ht : IsGaussPoint (K := L) r t) :
    IsGaussPoint (K := K) r t := by
  intro P
  have h := ht (P.map (algebraMap K L))
  rw [gaussNNNorm_map_algebraMap, Polynomial.eval₂_map, ← hMap] at h
  exact h

/-- A Gauss point for the larger coefficient field is a Gauss point for the
smaller field at the same radius. -/
theorem IsGaussPoint.restrict_coefficients [IsScalarTower K L E] (ht : IsGaussPoint (K := L) r t) :
    IsGaussPoint (K := K) r t :=
  ht.restrict_coefficients_of_algebraMap_eq (IsScalarTower.algebraMap_eq K L E)

namespace TateDisk

variable [IsUltrametricDist K] [IsUltrametricDist L] [IsUltrametricDist E] [CompleteSpace E]
  [Fact (0 < r)]

theorem taylor_translateToGaussPoint_mapCoefficients_of_algebraMap_eq
    (hMap : algebraMap K E = (algebraMap L E).comp (algebraMap K L))
    (ht : IsGaussPoint (K := L) r t)
    (f : TateDisk K r) :
    taylor r (translateToGaussPoint ht (mapCoefficients r f)) =
      taylor r (translateToGaussPoint (ht.restrict_coefficients_of_algebraMap_eq hMap) f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_taylor r).comp ((isometry_translateToGaussPoint ht).continuous.comp
        (isometry_mapCoefficients r).continuous))
      ((continuous_taylor r).comp
        (isometry_translateToGaussPoint (ht.restrict_coefficients_of_algebraMap_eq hMap)).continuous)
  | ih P =>
    simp only [mapCoefficients_coe, taylor_translateToGaussPoint_coe]
    change (↑(Polynomial.taylor t (((P : K[X]).map (algebraMap K L)).map (algebraMap L E))) : E⟦X⟧) =
      ↑(Polynomial.taylor t ((P : K[X]).map (algebraMap K E)))
    rw [Polynomial.map_map, ← hMap]

theorem taylor_translateToGaussPoint_mapCoefficients [IsScalarTower K L E]
    (ht : IsGaussPoint (K := L) r t) (f : TateDisk K r) :
    taylor r (translateToGaussPoint ht (mapCoefficients r f)) =
      taylor r (translateToGaussPoint (ht.restrict_coefficients (K := K)) f) :=
  taylor_translateToGaussPoint_mapCoefficients_of_algebraMap_eq
    (IsScalarTower.algebraMap_eq K L E) ht f

end TateDisk
end GaussPoint

end EValuesFactorization
