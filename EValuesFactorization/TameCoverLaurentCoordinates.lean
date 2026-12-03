import EValuesFactorization.LaurentRegularSingularRadius
import EValuesFactorization.TateDiskFromRadius
import EValuesFactorization.TateLaurentTaylor
import FormalAmbientDifferentialField
import Mathlib.Algebra.Group.Int.TypeTags

/-! Analytic Laurent realizations of the formal coefficients and finite log factors. -/

noncomputable section

open scoped LaurentSeries Polynomial NNReal ENNReal

namespace EValuesFactorization.TateDisk

open LaurentPolynomial StrictEUnit HahnSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {r : ℝ≥0} [Fact (0 < r)]

variable (A : Type*) [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A]

private theorem laurentTaylor_coordinate_zpow (n : ℤ) :
    laurentTaylor (K := K) r A (((laurentCoordinate (K := K) r A) ^ n : Aˣ) : A) = single n 1 := by
  let t := laurentTaylor (K := K) r A
  let u := laurentCoordinate (K := K) r A
  let g := (seriesMonomialHom (k := K)).toHomUnits
  have hg : Units.map t.toMonoidHom u = g (Multiplicative.ofAdd (1 : ℤ)) := by
    apply Units.ext
    change laurentTaylor r A (u : A) = (g (Multiplicative.ofAdd (1 : ℤ)) : K⸨X⸩)
    rw [laurentCoordinate_val, laurentTaylor_algebraMap, powerToLaurentTaylor_coordinate] <;> rfl
  change ((Units.map t.toMonoidHom (u ^ n) : (K⸨X⸩)ˣ) : K⸨X⸩) = _
  rw [map_zpow, hg, ← map_zpow, ← Int.ofAdd_mul, one_mul] <;> rfl

/-- A closed disk strictly within the ordinary Laurent radius realizes the
series after inverting its coordinate. This includes the finite principal part. -/
theorem exists_laurentTaylor_eq_of_lt_radius (f : K⸨X⸩)
    (h : (r : ℝ≥0∞) < powerSeriesRadius (laurentPowerTail f 0)) :
    ∃ a : A, laurentTaylor (K := K) r A a = f := by
  have hPart : laurentPowerTail f f.order = f.powerSeriesPart := by
    ext n
    rw [laurentPowerTail, PowerSeries.coeff_mk, LaurentSeries.powerSeriesPart_coeff]
  have hPower : (r : ℝ≥0∞) < powerSeriesRadius f.powerSeriesPart := by
    rwa [← hPart, powerSeriesRadius_laurentPowerTail f f.order 0]
  obtain ⟨a, ha⟩ := exists_taylor_eq_of_lt_powerSeriesRadius (r := r) f.powerSeriesPart hPower
  refine ⟨((laurentCoordinate (K := K) r A ^ f.order : Aˣ) : A) * algebraMap (TateDisk K r) A a, ?_⟩
  rw [map_mul, laurentTaylor_coordinate_zpow, laurentTaylor_algebraMap, powerToLaurentTaylor,
    RingHom.comp_apply, ha]
  exact LaurentSeries.single_order_mul_powerSeriesPart f

variable [Algebra K A] [IsScalarTower K (TateDisk K r) A]

private abbrev laurentBaseToDisk : LaurentPolynomial K →+* A :=
  LaurentPolynomial.eval₂ (algebraMap K A) (laurentCoordinate (K := K) r A)

/-- Evaluation at the invertible disk coordinate, with the log variable left
formal, realizes every finite Laurent–log factor on the disk. -/
def laurentLogBaseToDisk : LaurentLogBase K →+* A[X] :=
  Polynomial.mapRingHom (laurentBaseToDisk (K := K) (r := r) A)

theorem laurentLogBaseToDisk_taylor (p : LaurentLogBase K) :
    laurentLogTaylor (K := K) r A (laurentLogBaseToDisk (r := r) A p) = formalBaseEmbedding p := by
  let t := laurentTaylor (K := K) r A
  let e := laurentBaseToDisk (K := K) (r := r) A
  have h (f : LaurentPolynomial K) : t (e f) = laurentPolynomialToSeries f := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | C_mul_T n c =>
        rw [show e (C c * T n) = algebraMap K A c * (laurentCoordinate (K := K) r A ^ n).val from
          LaurentPolynomial.eval₂_C_mul_T _ _ _ _, map_mul, laurentTaylor_coordinate_zpow]
        have hc : t (algebraMap K A c) = single 0 c := by
          rw [IsScalarTower.algebraMap_apply K (TateDisk K r) A, laurentTaylor_algebraMap]
          change HahnSeries.ofPowerSeries ℤ K (taylor r (algebraMap K (TateDisk K r) c)) = _
          rw [taylor_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
        rw [hc, HahnSeries.single_mul_single, zero_add, mul_one, ← LaurentPolynomial.single_eq_C_mul_T]
        exact (laurentPolynomialToSeries_single n c).symm
  change algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) ((p.map e).map t) =
    algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) (p.map laurentPolynomialToSeries.toRingHom)
  congr 1
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
  exact h (p.coeff j)

/-- A finite Laurent–log matrix factor that is a unit over the base remains
an analytic unit after passage to the localized disk. -/
theorem exists_laurentLogBaseUnit_toDisk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : (Matrix ι ι (LaurentLogBase K))ˣ) :
    ∃ V : (Matrix ι ι A[X])ˣ,
      V.val.map (laurentLogTaylor (K := K) r A) = W.val.map formalBaseEmbedding.toRingHom := by
  refine ⟨Units.map (laurentLogBaseToDisk (r := r) A).mapMatrix.toMonoidHom W, ?_⟩
  exact Matrix.ext fun i j => laurentLogBaseToDisk_taylor (r := r) A (W.val i j)

end EValuesFactorization.TateDisk
