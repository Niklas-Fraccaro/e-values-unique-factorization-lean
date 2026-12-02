import FiniteConnectionScalarElimination
import FiniteLogSystemScalarODE
import LaurentEulerDerivation

/-! Each Laurent Frobenius coefficient satisfies a nonzero scalar polynomial ODE. -/

noncomputable section

open HahnSeries Polynomial StrictEUnit
open scoped LaurentSeries PowerSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1300000 in
/-- The entries of a Frobenius prefactor generate a finite differential span
over the rational functions. -/
theorem hasPolynomialScalarDifferentialRelation_of_laurentEulerEquation
    (A : Matrix ι ι (RatFunc K)) (Y : Matrix ι ι K⸨X⸩) (M : Matrix ι ι K)
    (hY : Y.map laurentEuler = (algebraMap (RatFunc K) K⸨X⸩).mapMatrix A * Y -
      Y * (algebraMap K K⸨X⸩).mapMatrix M) :
    ∀ i j, HasPolynomialScalarDifferentialRelation (k := K)
      stage14_laurentAlgebraDerivation (Y i j) := by
  letI : SMul K K⸨X⸩ := Algebra.toSMul
  letI : SMul K (RatFunc K) := Algebra.toSMul
  letI : Module K K⸨X⸩ := Algebra.toModule
  letI : Module K (RatFunc K) := Algebra.toModule
  letI : IsScalarTower K (RatFunc K) K⸨X⸩ := stage14_rationalLaurentScalarTower
  let S := Submodule.span (RatFunc K) (Set.range (fun ij : ι × ι => Y ij.1 ij.2))
  have hMem (i j : ι) : Y i j ∈ S := Submodule.subset_span ⟨(i, j), rfl⟩
  let φ := algebraMap (RatFunc K) K⸨X⸩
  let c := algebraMap K K⸨X⸩
  have hLeft (i j : ι) : (φ.mapMatrix A * Y) i j ∈ S := by
    rw [Matrix.mul_apply]
    apply Submodule.sum_mem
    intro l _
    change φ (A i l) * Y l j ∈ S
    exact S.smul_mem (A i l) (hMem l j)
  have hRight (i j : ι) : (Y * c.mapMatrix M) i j ∈ S := by
    rw [Matrix.mul_apply]
    apply Submodule.sum_mem
    intro l _
    change Y i l * algebraMap K K⸨X⸩ (M l j) ∈ S
    rw [mul_comm, IsScalarTower.algebraMap_apply K (RatFunc K) K⸨X⸩]
    exact S.smul_mem (algebraMap K (RatFunc K) (M l j)) (hMem i l)
  have hStable : ∀ f ∈ S, stage14_laurentAlgebraDerivation f ∈ S := by
    apply differential_span_stable stage14_rationalOrdinaryDerivation stage14_laurentAlgebraDerivation
      (fun a => stage14_rationalLaurent_differential a)
    rintro f ⟨⟨i, j⟩, rfl⟩
    have hEntry : laurentEuler (Y i j) = (φ.mapMatrix A * Y) i j - (Y * c.mapMatrix M) i j :=
      congrArg (fun B : Matrix ι ι K⸨X⸩ => B i j) hY
    have h := S.smul_mem RatFunc.X⁻¹ (S.sub_mem (hLeft i j) (hRight i j))
    rw [Algebra.smul_def, rationalLaurent_inverse_coordinate, ← hEntry] at h
    exact h
  intro i j
  exact finiteDifferentialSpan_polynomialScalarRelation stage14_laurentAlgebraDerivation
    ⟨S, Submodule.fg_span (Set.finite_range _), hStable, hMem i j⟩

/-- Polynomial clearing of the Euler equation preserves the conclusion for
the original Laurent prefactor. -/
theorem hasPolynomialScalarDifferentialRelation_of_clearedLaurentEulerEquation
    (T : K[X]) (hT : T ≠ 0) (U : Matrix ι ι K[X]) (Y : Matrix ι ι K⸨X⸩) (M : Matrix ι ι K)
    (hY : ofPowerSeries ℤ K (T : K⟦X⟧) • (Y.map laurentEuler + Y * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) =
      ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U * Y) :
    ∀ i j, HasPolynomialScalarDifferentialRelation (k := K)
      stage14_laurentAlgebraDerivation (Y i j) := by
  let τ : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let φ : RatFunc K →+* K⸨X⸩ := algebraMap (RatFunc K) K⸨X⸩
  let T' : K⸨X⸩ := φ (τ T)
  let A : Matrix ι ι (RatFunc K) := fun i j => (τ T)⁻¹ * τ (U i j)
  have hT' : T' ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (RatFunc.algebraMap_ne_zero hT)
  have hPoly (Q : K[X]) : φ (τ Q) = ofPowerSeries ℤ K (Q : K⟦X⟧) := by
    rw [← IsScalarTower.algebraMap_apply K[X] (RatFunc K) K⸨X⸩, Polynomial.algebraMap_hahnSeries_apply]
  have hM : (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M = (algebraMap K K⸨X⸩).mapMatrix M :=
    Matrix.ext fun i j => (LaurentSeries.algebraMap_apply K (M i j)).symm
  have hU : ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U =
      φ.mapMatrix (τ.mapMatrix U) := Matrix.ext fun i j => (hPoly (U i j)).symm
  have h := congrArg (fun B : Matrix ι ι K⸨X⸩ => T'⁻¹ • B) hY
  change T'⁻¹ • (ofPowerSeries ℤ K (T : K⟦X⟧) •
      (Y.map laurentEuler + Y * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M)) =
    T'⁻¹ • (((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).mapMatrix U * Y) at h
  rw [← hPoly T, hU, hM, smul_smul, inv_mul_cancel₀ hT', one_smul, ← Matrix.smul_mul] at h
  have hA : T'⁻¹ • φ.mapMatrix (τ.mapMatrix U) = φ.mapMatrix A := by
    ext i j : 1
    change T'⁻¹ * φ (τ (U i j)) = φ ((τ T)⁻¹ * τ (U i j))
    rw [map_mul, map_inv₀]
  rw [hA] at h
  exact hasPolynomialScalarDifferentialRelation_of_laurentEulerEquation A Y M (eq_sub_of_add_eq h)

end EValuesFactorization
