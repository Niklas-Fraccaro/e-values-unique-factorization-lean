import EValuesFactorization.FiniteExtensionNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Finite coefficient extensions for roots of unity and roots of uniformizers. -/

noncomputable section

open Polynomial
open scoped NNReal Topology

namespace EValuesFactorization

section BoundedSMul

variable (p : ℕ) [Fact p.Prime] {K L : Type*} [NormedField K] [NormedField L]
  [NormedAlgebra K L] [Algebra ℤ_[p] K] [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] K L]

/-- In a normed coefficient extension, use the existing integer scalar tower
to transport boundedness of the p-adic integer action. -/
theorem padicIntBoundedSMul_of_normedAlgebraTower [IsBoundedSMul ℤ_[p] K] :
    IsBoundedSMul ℤ_[p] L := by
  apply IsBoundedSMul.of_norm_smul_le
  intro z a
  rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply ℤ_[p] K L, norm_algebraMap']
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg a)
  rw [Algebra.algebraMap_eq_smul_one]
  simpa only [norm_one, mul_one] using (norm_smul_le z (1 : K))

end BoundedSMul

section Norm

variable (p : ℕ) [Fact p.Prime] {K L : Type*}
  [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Equip a finite extension of a finite p-adic field with the extended norm. -/
abbrev finitePadicExtensionNormedField : NontriviallyNormedField L := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact finiteExtensionNormedField (K := K) (L := L)

abbrev finitePadicExtensionNormedAlgebra :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    NormedAlgebra K L := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact finiteExtensionNormedAlgebra (K := K) (L := L)

theorem finitePadicExtension_isUltrametricDist :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    IsUltrametricDist L := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact finiteExtension_isUltrametricDist (K := K) (L := L)

theorem finitePadicExtension_complete :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    CompleteSpace L := by
  letI : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  exact finiteExtension_complete (K := K) (L := L)

/-- Give the extension its p-adic normed algebra structure using the existing
algebra tower, as for a splitting field. -/
abbrev finitePadicExtensionBaseNormedAlgebraOfTower
    [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L] :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    NormedAlgebra ℚ_[p] L := by
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  exact NormedAlgebra.restrictScalars ℚ_[p] K L

/-- The extended norm agrees with the p-adic norm along the composed
algebra map. -/
abbrev finitePadicExtensionBaseNormedAlgebra :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    NormedAlgebra ℚ_[p] L := by
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI : Algebra ℚ_[p] L := ((algebraMap K L).comp (algebraMap ℚ_[p] K)).toAlgebra
  letI : IsScalarTower ℚ_[p] K L := IsScalarTower.of_algebraMap_eq' rfl
  exact finitePadicExtensionBaseNormedAlgebraOfTower (K := K) (L := L) p

theorem finitePadicExtension_scalarTower :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
    letI := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
    IsScalarTower ℚ_[p] K L := by
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem finitePadicExtension_finiteDimensional :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    letI := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
    FiniteDimensional ℚ_[p] L := by
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtensionBaseNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtension_scalarTower (K := K) (L := L) p
  exact FiniteDimensional.trans ℚ_[p] K L

variable [Algebra ℤ_[p] K]

abbrev finitePadicExtensionPadicIntAlgebra : Algebra ℤ_[p] L :=
  ((algebraMap K L).comp (algebraMap ℤ_[p] K)).toAlgebra

omit [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [IsUltrametricDist K] [FiniteDimensional K L] in
theorem finitePadicExtension_padicIntScalarTower :
    letI := finitePadicExtensionPadicIntAlgebra (K := K) (L := L) p
    IsScalarTower ℤ_[p] K L := by
  letI := finitePadicExtensionPadicIntAlgebra (K := K) (L := L) p
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem finitePadicExtension_padicIntBoundedSMul [IsBoundedSMul ℤ_[p] K] :
    letI := finitePadicExtensionNormedField (K := K) (L := L) p
    letI := finitePadicExtensionPadicIntAlgebra (K := K) (L := L) p
    IsBoundedSMul ℤ_[p] L := by
  letI := finitePadicExtensionNormedField (K := K) (L := L) p
  letI := finitePadicExtensionNormedAlgebra (K := K) (L := L) p
  letI := finitePadicExtensionPadicIntAlgebra (K := K) (L := L) p
  letI := finitePadicExtension_padicIntScalarTower (K := K) (L := L) p
  exact padicIntBoundedSMul_of_normedAlgebraTower (K := K) (L := L) p

end Norm

section Roots

variable (K : Type*) [Field K] [CharZero K]

/-- The algebraic splitting field used to adjoin a primitive root of unity. -/
abbrev PrimitiveRootExtension (n : ℕ) := (cyclotomic n K).SplittingField

omit [CharZero K] in
private theorem exists_isPrimitiveRoot_of_splits_cyclotomic {L : Type*} [Field L] [CharZero L] [Algebra K L]
    {n : ℕ} (hn : 0 < n) (hSplit : (cyclotomic n K).Splits (algebraMap K L)) :
    ∃ ζ : L, IsPrimitiveRoot ζ n := by
  have hDegree : (cyclotomic n K).degree ≠ 0 := by
    rw [degree_eq_natDegree (cyclotomic_ne_zero n K), natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := Polynomial.exists_root_of_splits (algebraMap K L) hSplit hDegree
  have hRoot : IsRoot (cyclotomic n L) ζ := by
    rw [IsRoot.def, ← map_cyclotomic n (algebraMap K L), eval_map]
    exact hζ
  exact ⟨ζ, (isRoot_cyclotomic_iff_charZero hn).mp hRoot⟩

theorem exists_isPrimitiveRoot_primitiveRootExtension {n : ℕ} (hn : 0 < n) :
    ∃ ζ : PrimitiveRootExtension K n, IsPrimitiveRoot ζ n :=
  exists_isPrimitiveRoot_of_splits_cyclotomic K hn (SplittingField.splits (cyclotomic n K))

/-- The algebraic splitting field used to adjoin a root of a scalar. -/
abbrev PowerRootExtension (a : K) (m : ℕ) := ((X : K[X]) ^ m - C a).SplittingField

omit [CharZero K] in
private theorem exists_pow_eq_of_splits {L : Type*} [Field L] [Algebra K L] (a : K) {m : ℕ}
    (hm : 0 < m) (hSplit : ((X : K[X]) ^ m - C a).Splits (algebraMap K L)) :
    ∃ x : L, x ^ m = algebraMap K L a := by
  let P : K[X] := X ^ m - C a
  have hDegree : P.degree ≠ 0 := by
    rw [show P = X ^ m - C a from rfl, degree_X_pow_sub_C hm]
    exact_mod_cast hm.ne'
  obtain ⟨x, hx⟩ := Polynomial.exists_root_of_splits (algebraMap K L) hSplit hDegree
  exact ⟨x, sub_eq_zero.mp (by simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using hx)⟩

omit [CharZero K] in
theorem exists_pow_eq_powerRootExtension (a : K) {m : ℕ} (hm : 0 < m) :
    ∃ x : PowerRootExtension K a m, x ^ m = algebraMap K (PowerRootExtension K a m) a :=
  exists_pow_eq_of_splits K a hm (SplittingField.splits ((X : K[X]) ^ m - C a))

/-- A single finite algebraic extension containing both a root of unity and
a chosen power root. -/
abbrev PrimitiveAndPowerRootExtension (n : ℕ) (a : K) (m : ℕ) :=
  (cyclotomic n K * ((X : K[X]) ^ m - C a)).SplittingField

theorem exists_isPrimitiveRoot_and_pow_eq_primitiveAndPowerRootExtension
    {n m : ℕ} (hn : 0 < n) (a : K) (hm : 0 < m) :
    let L := PrimitiveAndPowerRootExtension K n a m
    ∃ ζ x : L, IsPrimitiveRoot ζ n ∧ x ^ m = algebraMap K L a := by
  let L := PrimitiveAndPowerRootExtension K n a m
  have hSplit := SplittingField.splits (cyclotomic n K * ((X : K[X]) ^ m - C a))
  obtain ⟨hCyclotomic, hPower⟩ := (Polynomial.splits_mul_iff (algebraMap K L)
    (cyclotomic_ne_zero n K) (X_pow_sub_C_ne_zero hm a)).mp hSplit
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_splits_cyclotomic K hn hCyclotomic
  obtain ⟨x, hx⟩ := exists_pow_eq_of_splits K a hm hPower
  exact ⟨ζ, x, hζ, hx⟩

end Roots

/-- The norm of a root in an isometric finite extension has the indicated
real power. -/
theorem nnnorm_eq_rpow_of_pow_eq_algebraMap {K L : Type*} [NormedField K] [NormedField L]
    [NormedAlgebra K L] {a : K} {x : L} {m : ℕ} (hm : 0 < m)
    (hx : x ^ m = algebraMap K L a) : ‖x‖₊ = ‖a‖₊ ^ (1 / (m : ℝ)) := by
  rw [← nnnorm_algebraMap' L a, ← hx, nnnorm_pow, ← NNReal.rpow_natCast_mul]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_one_div_cancel hmR, NNReal.rpow_one]

/-- Positive roots of any number strictly between zero and one provide
interior radii arbitrarily close to one. -/
theorem exists_powerRoot_radius_between {a R : ℝ≥0} (ha₀ : a ≠ 0) (ha₁ : a < 1) (hR : R < 1) :
    ∃ m : ℕ, 0 < m ∧ R < a ^ (1 / (m : ℝ)) ∧ a ^ (1 / (m : ℝ)) < 1 := by
  have hCont : Filter.Tendsto (fun u : ℝ => (a : ℝ) ^ u) (𝓝 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (NNReal.coe_ne_zero.mpr ha₀) (b := 0)).tendsto
  have hT := hCont.comp (tendsto_const_div_atTop_nhds_zero_nat 1)
  have hR' : (R : ℝ) < 1 := by exact_mod_cast hR
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hT.eventually_const_lt hR')
  refine ⟨N + 1, Nat.succ_pos _, ?_, NNReal.rpow_lt_one ha₁ (one_div_pos.mpr ?_)⟩
  · have h := hN (N + 1) (Nat.le_succ N)
    exact_mod_cast h
  · exact_mod_cast Nat.succ_pos N

end EValuesFactorization
