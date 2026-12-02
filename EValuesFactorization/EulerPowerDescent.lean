import EValuesFactorization.ChristolFallingCoefficients
import EValuesFactorization.TateDiskPowerDescent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Descent of meromorphic Euler connections with supported normalized reductions. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries LaurentSeries NNReal

namespace EValuesFactorization

variable {K : Type*} [Field K]

theorem downsamplePowerSeries_euler (m : ℕ) (f : K⟦X⟧) :
    downsamplePowerSeries m (powerSeriesEuler f) =
      (m : K) • powerSeriesEuler (downsamplePowerSeries m f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_downsamplePowerSeries, coeff_powerSeriesEuler, PowerSeries.coeff_smul,
    Nat.cast_mul, smul_eq_mul, mul_assoc]

/-- In the descended variable the Euler derivation is multiplied by the power degree. -/
theorem formalLaurentExpand_euler_of_support {m : ℕ} (hm : 0 < m) (f : K⟦X⟧)
    (hs : ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n f = 0) :
    TateDisk.formalLaurentExpand K m hm
      (((m : K) • powerSeriesEuler (downsamplePowerSeries m f) : K⟦X⟧) : K⸨X⸩) =
      (powerSeriesEuler f : K⸨X⸩) := by
  rw [← downsamplePowerSeries_euler]
  apply formalLaurentExpand_downsamplePowerSeries hm
  intro n hn
  rw [coeff_powerSeriesEuler, hs n hn, mul_zero]

private theorem formalLaurentExpand_const {m : ℕ} (hm : 0 < m) (c : K) :
    TateDisk.formalLaurentExpand K m hm ((PowerSeries.C K c : K⟦X⟧) : K⸨X⸩) =
      ((PowerSeries.C K c : K⟦X⟧) : K⸨X⸩) := by
  have hs : ∀ n : ℕ, ¬ m ∣ n → PowerSeries.coeff K n (PowerSeries.C K c) = 0 := by
    intro n hn
    have hn' : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero m)
    rw [PowerSeries.coeff_C, if_neg hn']
  have hdown : downsamplePowerSeries m (PowerSeries.C K c) = PowerSeries.C K c := by
    apply PowerSeries.ext
    intro n
    simp only [coeff_downsamplePowerSeries, PowerSeries.coeff_C, mul_eq_zero,
      hm.ne', false_or]
  simpa only [hdown] using formalLaurentExpand_downsamplePowerSeries hm (PowerSeries.C K c) hs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the normalized solution matrix has only degrees divisible by `m`, the
formal Euler connection also comes from the descended variable. -/
theorem exists_formalEulerConnection_descent {m : ℕ} (hm : 0 < m)
    (Z D : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = 1)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n (Z i j) = 0)
    (hEq : D * Z = Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M) :
    let Z' := Z.map (downsamplePowerSeries m)
    ∃ D' : Matrix ι ι K⟦X⟧,
      D' * Z' = (m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M ∧
      ∀ i j, TateDisk.formalLaurentExpand K m hm (D' i j : K⸨X⸩) = (D i j : K⸨X⸩) := by
  let Z' := Z.map (downsamplePowerSeries m)
  let φ := HahnSeries.ofPowerSeries ℤ K
  let ψ := (TateDisk.formalLaurentExpand K m hm).comp φ
  have hz : ψ.mapMatrix Z' = φ.mapMatrix Z :=
    Matrix.ext fun i j => formalLaurentExpand_downsamplePowerSeries hm (Z i j) (hZ i j)
  have hδ : ψ.mapMatrix ((m : K) • Z'.map powerSeriesEuler) =
      φ.mapMatrix (Z.map powerSeriesEuler) :=
    Matrix.ext fun i j => formalLaurentExpand_euler_of_support hm (Z i j) (hZ i j)
  have hc : ψ.mapMatrix ((PowerSeries.C K).mapMatrix M) =
      φ.mapMatrix ((PowerSeries.C K).mapMatrix M) :=
    Matrix.ext fun i j => formalLaurentExpand_const hm (M i j)
  have hZ'₀ : (PowerSeries.constantCoeff K).mapMatrix Z' = 1 := by
    apply Matrix.ext
    intro i j
    change PowerSeries.constantCoeff K (downsamplePowerSeries m (Z i j)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_downsamplePowerSeries, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun A : Matrix ι ι K => A i j) hZ₀
  have hZ'unit : IsUnit Z' := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det, hZ'₀, Matrix.det_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hZ'unit
  let W := (m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M
  let D' := W * (↑u⁻¹ : Matrix ι ι K⟦X⟧)
  have hD' : D' * Z' = W := by rw [← hu, show D' = W * ↑u⁻¹ from rfl, mul_assoc, Units.inv_mul, mul_one]
  have hW : ψ.mapMatrix W = φ.mapMatrix (D * Z) := by
    change ψ.mapMatrix ((m : K) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C K).mapMatrix M) = _
    rw [hEq, map_add, map_mul, map_add, map_mul, hz, hδ, hc]
  have hunit : IsUnit (φ.mapMatrix Z) := hz ▸ hu ▸ u.isUnit.map ψ.mapMatrix
  have hD : ψ.mapMatrix D' = φ.mapMatrix D := by
    apply hunit.mul_left_inj.mp
    rw [← hz, ← map_mul, hD', hW, map_mul, hz]
  exact ⟨D', hD', fun i j => congrArg (fun A : Matrix ι ι K⸨X⸩ => A i j) hD⟩

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {r : ℝ≥0} [Fact (0 < r)] {m : ℕ} [Fact (0 < r ^ m)]

/-- An analytic numerator and a denominator nonvanishing at the center give
a common denominator for the descended Euler connection on the smaller disk. -/
theorem exists_meromorphicEulerConnection_descent (hm : 0 < m)
    (a : Matrix ι ι (TateDisk F r)) (b : TateDisk F r)
    (Z D : Matrix ι ι F⟦X⟧) (M : Matrix ι ι F)
    (hb : TateDisk.evalAtZero r b ≠ 0)
    (ha : ∀ i j, TateDisk.taylor r (a i j) = TateDisk.taylor r b * D i j)
    (hZ₀ : (PowerSeries.constantCoeff F).mapMatrix Z = 1)
    (hZ : ∀ i j n, ¬ m ∣ n → PowerSeries.coeff F n (Z i j) = 0)
    (hEq : D * Z = Z.map powerSeriesEuler + Z * (PowerSeries.C F).mapMatrix M) :
    let Z' := Z.map (downsamplePowerSeries m)
    ∃ D' : Matrix ι ι F⟦X⟧,
      D' * Z' = (m : F) • Z'.map powerSeriesEuler + Z' * (PowerSeries.C F).mapMatrix M ∧
      TateDisk.evalAtZero (r ^ m) (TateDisk.downsample b) ≠ 0 ∧
      ∀ i j, TateDisk.formalLaurentExpand F m hm (D' i j : F⸨X⸩) = (D i j : F⸨X⸩) ∧
        TateDisk.taylor (r ^ m) (TateDisk.downsample (a i j)) =
          TateDisk.taylor (r ^ m) (TateDisk.downsample b) * D' i j := by
  obtain ⟨D', hD', ht⟩ := exists_formalEulerConnection_descent hm Z D M hZ₀ hZ hEq
  have hdenom : TateDisk.evalAtZero (r ^ m) (TateDisk.downsample b) ≠ 0 := by
    rwa [TateDisk.evalAtZero_downsample hm]
  exact ⟨D', hD', hdenom, fun i j => ⟨ht i j, (TateDisk.downsample_quotient hm (a i j) b
    (D' i j) (D i j) hb (ht i j) (ha i j)).2⟩⟩

end EValuesFactorization
