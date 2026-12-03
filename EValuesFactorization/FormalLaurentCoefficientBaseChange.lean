import EValuesFactorization.FormalCoverDifferential
import EValuesFactorization.LaurentCoefficientMap
import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.TateEulerSystemBaseChange

/-! Coefficient extension of formal Laurent and Laurent–log expansions. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit WideE
open scoped LaurentSeries Polynomial PowerSeries

set_option synthInstance.maxHeartbeats 85000

section Fields

variable {K L : Type*} [Field K] [Field L]

@[simp]
theorem laurentPowerTail_map (f : K →+* L) (x : K⸨X⸩) (s : ℤ) :
    laurentPowerTail (laurentSeriesMap f x) s = PowerSeries.map f (laurentPowerTail x s) := by
  ext n
  simp only [laurentPowerTail, PowerSeries.coeff_mk, PowerSeries.coeff_map, laurentSeriesMap_coeff]

local notation "BK" => (K⸨X⸩)[X]
local notation "BL" => (L⸨X⸩)[X]
local notation "FK" => RatFunc K⸨X⸩
local notation "FL" => RatFunc L⸨X⸩

/-- Extend the Laurent coefficients, keeping the formal logarithm fixed. -/
def formalLaurentLogMap (f : K →+* L) : BK →+* BL :=
  Polynomial.mapRingHom (laurentSeriesMap f)

theorem formalLaurentLogMap_apply (f : K →+* L) (p : BK) :
    formalLaurentLogMap f p = p.map (laurentSeriesMap f) := rfl

/-- The induced coefficient change on the Laurent–log fraction field. -/
def formalRatFuncCoefficientMap (f : K →+* L) : FK →+* FL :=
  RatFunc.mapRingHom (formalLaurentLogMap f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (laurentSeriesMap_injective f)))

@[simp]
theorem formalRatFuncCoefficientMap_algebraMap (f : K →+* L) (p : BK) :
    formalRatFuncCoefficientMap f (algebraMap BK FK p) =
      algebraMap BL FL (formalLaurentLogMap f p) := by
  have h := RatFunc.map_apply_div (formalLaurentLogMap f)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (laurentSeriesMap_injective f))) p 1
  simpa only [map_one, div_one] using h

@[simp]
theorem formalRatFuncCoefficientMap_C (f : K →+* L) (x : K⸨X⸩) :
    formalRatFuncCoefficientMap f (RatFunc.C x) = RatFunc.C (laurentSeriesMap f x) := by
  simp only [← RatFunc.algebraMap_C, formalRatFuncCoefficientMap_algebraMap,
    formalLaurentLogMap_apply, Polynomial.map_C]

@[simp]
theorem formalRatFuncCoefficientMap_X (f : K →+* L) :
    formalRatFuncCoefficientMap f RatFunc.X = RatFunc.X := by
  simp only [← RatFunc.algebraMap_X, formalRatFuncCoefficientMap_algebraMap,
    formalLaurentLogMap_apply, Polynomial.map_X]

theorem laurentSeriesMap_formalLaurentExpand (f : K →+* L) (m : ℕ) (hm : 0 < m)
    (x : K⸨X⸩) :
    laurentSeriesMap f (TateDisk.formalLaurentExpand K m hm x) =
      TateDisk.formalLaurentExpand L m hm (laurentSeriesMap f x) := by
  ext i
  by_cases hi : i ∈ Set.range (fun j : ℤ => (m : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hi
    rw [laurentSeriesMap_coeff, TateDisk.formalLaurentExpand_coeff_mul,
      TateDisk.formalLaurentExpand_coeff_mul, laurentSeriesMap_coeff]
  · rw [laurentSeriesMap_coeff, TateDisk.formalLaurentExpand_coeff_notin_range m hm _ hi,
      TateDisk.formalLaurentExpand_coeff_notin_range m hm _ hi, map_zero]

theorem formalRatFuncCoefficientMap_formalRatFuncExpand (f : K →+* L) (m : ℕ) (hm : 0 < m)
    (x : FK) :
    formalRatFuncCoefficientMap f (TateDisk.formalRatFuncExpand K m hm x) =
      TateDisk.formalRatFuncExpand L m hm (formalRatFuncCoefficientMap f x) := by
  have h (p : BK) :
      formalRatFuncCoefficientMap f (TateDisk.formalRatFuncExpand K m hm (algebraMap BK FK p)) =
        TateDisk.formalRatFuncExpand L m hm (formalRatFuncCoefficientMap f (algebraMap BK FK p)) := by
    rw [TateDisk.formalRatFuncExpand_algebraMap, formalRatFuncCoefficientMap_algebraMap,
      formalRatFuncCoefficientMap_algebraMap, TateDisk.formalRatFuncExpand_algebraMap]
    congr 1
    ext n
    simp only [formalLaurentLogMap_apply, Polynomial.coeff_map, laurentSeriesMap_formalLaurentExpand]
  obtain ⟨p, r, _, rfl⟩ := IsFractionRing.div_surjective (A := BK) x
  simp only [map_div₀, h]

private theorem formalLaurentLogMap_logPolynomialEuler (f : K →+* L) (c : K) (p : BK) :
    formalLaurentLogMap f (logPolynomialEuler c p) =
      logPolynomialEuler (f c) (formalLaurentLogMap f p) := by
  have h (a : BK) : formalLaurentLogMap f (coefficientEuler a) =
      coefficientEuler (formalLaurentLogMap f a) := by
    ext i
    simp only [formalLaurentLogMap_apply, Polynomial.coeff_map, coefficientEuler_coeff,
      laurentSeriesMap_euler]
  unfold logPolynomialEuler
  rw [(formalLaurentLogMap f).map_add, (formalLaurentLogMap f).map_mul, h]
  simp only [formalLaurentLogMap_apply, Polynomial.map_C, laurentSeriesMap_single,
    Polynomial.derivative_map]

variable [CharZero K] [CharZero L]

omit [CharZero K] [CharZero L] in
theorem formalLaurentLogDerivation_map (f : K →+* L) (q : ℕ) (p : BK) :
    formalLaurentLogDerivation q (formalLaurentLogMap f p) =
      formalLaurentLogMap f (formalLaurentLogDerivation q p) := by
  change algebraMap L BL ((q : L)⁻¹) * logPolynomialEuler (q : L) (formalLaurentLogMap f p) =
    formalLaurentLogMap f (algebraMap K BK ((q : K)⁻¹) * logPolynomialEuler (q : K) p)
  rw [map_mul, formalLaurentLogMap_logPolynomialEuler, map_natCast,
    formalLaurentLog_algebraMap, formalLaurentLog_algebraMap]
  simp only [formalLaurentLogMap_apply, Polynomial.map_C, laurentSeriesMap_single,
    map_inv₀, map_natCast]

/-- Normalized Euler differentiation commutes with coefficient extension. -/
theorem formalAmbientDerivation_coefficientMap (f : K →+* L) (q : ℕ) (hq : q ≠ 0) (x : FK) :
    formalAmbientDerivation q hq (formalRatFuncCoefficientMap f x) =
      formalRatFuncCoefficientMap f (formalAmbientDerivation q hq x) := by
  let e := formalRatFuncCoefficientMap f
  let d := formalAmbientDerivation (k := K) q hq
  let d' := formalAmbientDerivation (k := L) q hq
  let i := algebraMap BK FK
  have h (p : BK) : d' (e (i p)) = e (d (i p)) := by
    change formalAmbientDerivation q hq (formalRatFuncCoefficientMap f (algebraMap BK FK p)) =
      formalRatFuncCoefficientMap f (formalAmbientDerivation q hq (algebraMap BK FK p))
    rw [formalRatFuncCoefficientMap_algebraMap, formalLaurentLogDerivation_to_field,
      formalLaurentLogDerivation_to_field, formalLaurentLogDerivation_map,
      formalRatFuncCoefficientMap_algebraMap]
  obtain ⟨p, r, _, rfl⟩ := IsFractionRing.div_surjective (A := BK) x
  change d' (e (i p / i r)) = e (d (i p / i r))
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀, h]

end Fields

section Normed

variable {K L : Type*} [NontriviallyNormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]

@[simp]
theorem powerSeriesRadius_laurentPowerTail_map_algebraMap (x : K⸨X⸩) (s : ℤ) :
    powerSeriesRadius (laurentPowerTail (laurentSeriesMap (algebraMap K L) x) s) =
      powerSeriesRadius (laurentPowerTail x s) := by
  rw [laurentPowerTail_map, powerSeriesRadius_map_algebraMap]

theorem matrixLaurentRadius_map_algebraMap {ι : Type*} (Y : Matrix ι ι K⸨X⸩) :
    matrixLaurentRadius (Y.map (laurentSeriesMap (algebraMap K L))) = matrixLaurentRadius Y := by
  simp only [matrixLaurentRadius, matrixPowerSeriesRadius, Matrix.map_apply,
    powerSeriesRadius_laurentPowerTail_map_algebraMap]

/-- The radius common to a Laurent matrix and its inverse is unchanged by an
isometric coefficient extension. -/
theorem min_matrixLaurentRadius_units_map_algebraMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : (Matrix ι ι K⸨X⸩)ˣ) :
    let e := (laurentSeriesMap (algebraMap K L)).mapMatrix (m := ι) |>.toMonoidHom
    min (matrixLaurentRadius (Units.map e Y).val) (matrixLaurentRadius ((Units.map e Y)⁻¹).val) =
      min (matrixLaurentRadius Y.val) (matrixLaurentRadius (Y⁻¹).val) := by
  let e := (laurentSeriesMap (algebraMap K L)).mapMatrix (m := ι) |>.toMonoidHom
  change min (matrixLaurentRadius (Units.map e Y).val) (matrixLaurentRadius ((Units.map e Y)⁻¹).val) =
    min (matrixLaurentRadius Y.val) (matrixLaurentRadius (Y⁻¹).val)
  rw [← map_inv]
  exact congrArg₂ min (matrixLaurentRadius_map_algebraMap (L := L) Y.val)
    (matrixLaurentRadius_map_algebraMap (L := L) (Y⁻¹).val)

end Normed

end EValuesFactorization
