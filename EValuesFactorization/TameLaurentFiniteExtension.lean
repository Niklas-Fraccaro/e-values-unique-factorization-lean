import EValuesFactorization.TateDiskBaseChange
import EValuesFactorization.TateDiskUnits
import EValuesFactorization.PadicFiniteExtension

/-! Tame Laurent pullback and roots over finite coefficient extensions. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

/-- A single finite field containing the roots needed for a finite set of scalar equations. -/
abbrev FinitePowerRootExtension (K : Type*) [Field K] {ι : Type*} [Fintype ι]
    (c : ι → K) (m : ℕ) :=
  (∏ i, ((X : K[X]) ^ m - C (c i))).SplittingField

theorem exists_pow_eq_finitePowerRootExtension {K ι : Type*} [Field K] [Fintype ι]
    (c : ι → K) {m : ℕ} (hm : 0 < m) (i : ι) :
    ∃ b : FinitePowerRootExtension K c m, b ^ m = algebraMap K _ (c i) := by
  let P (j : ι) : K[X] := X ^ m - C (c j)
  let L := FinitePowerRootExtension K c m
  let f := algebraMap K L
  have hAll : (∏ j, P j).Splits f := SplittingField.splits _
  have hSplit := (splits_prod_iff f (fun j _ => X_pow_sub_C_ne_zero hm (c j))).mp hAll
    i (Finset.mem_univ _)
  have hDeg : (P i).degree ≠ 0 := by
    change (X ^ m - C (c i)).degree ≠ 0
    rw [degree_X_pow_sub_C hm]
    exact_mod_cast hm.ne'
  obtain ⟨b, hb⟩ := Polynomial.exists_root_of_splits f hSplit hDeg
  exact ⟨b, sub_eq_zero.mp (by simpa only [P, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using hb)⟩

universe u

/-- A complete coefficient field providing the finitely many scalar roots
needed for the tame charts. The coefficient field can be the ground field itself. -/
structure TameScalarRootField (K : Type u) [NontriviallyNormedField K]
    (p : ℕ) [Fact p.Prime] {ι : Type*} (c : ι → K) (m : ℕ) where
  Coeff : Type u
  normedField : NontriviallyNormedField Coeff
  normedAlgebra : letI := normedField; NormedAlgebra K Coeff
  padicAlgebra : letI := normedField; NormedAlgebra ℚ_[p] Coeff
  ultrametric : letI := normedField; IsUltrametricDist Coeff
  complete : letI := normedField; CompleteSpace Coeff
  roots : letI := normedField; letI := normedAlgebra
    ∀ i, ∃ b : Coeff, b ^ m = algebraMap K Coeff (c i)

/-- The splitting field supplies a complete coefficient field for a finite
collection over a finite extension of the p-adics. -/
def finiteTameScalarRootField {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ι : Type*} [Fintype ι] (c : ι → K) {m : ℕ} (hm : 0 < m) :
    TameScalarRootField K p c m :=
  { Coeff := FinitePowerRootExtension K c m
    normedField := finitePadicExtensionNormedField p
    normedAlgebra := finitePadicExtensionNormedAlgebra p
    padicAlgebra := finitePadicExtensionBaseNormedAlgebra (K := K) p
    ultrametric := finitePadicExtension_isUltrametricDist (K := K) p
    complete := finitePadicExtension_complete (K := K) p
    roots := exists_pow_eq_finitePowerRootExtension c hm }

/-- If the ground field already has the scalar roots, the lift needs no
coefficient extension. -/
def sameTameScalarRootField {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {ι : Type*} (c : ι → K) {m : ℕ} (hRoot : ∀ a : K, ∃ b : K, b ^ m = a) :
    TameScalarRootField K p c m :=
  { Coeff := K
    normedField := inferInstance
    normedAlgebra := inferInstance
    padicAlgebra := inferInstance
    ultrametric := inferInstance
    complete := inferInstance
    roots := fun i => hRoot (c i) }

namespace TateDisk

variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  (r : ℝ≥0) [Fact (0 < r)] (m : ℕ) [Fact (0 < r ^ m)]
  (A₀ A₁ : Type*) [CommRing A₀] [CommRing A₁]
  [Algebra (TateDisk K (r ^ m)) A₀] [Algebra (TateDisk L r) A₁]
  [IsLocalization.Away (coordinate (K := K) (r ^ m)) A₀]
  [IsLocalization.Away (coordinate (K := L) r) A₁]

theorem mapCoefficients_coordinate :
    mapCoefficients (K := K) (L := L) r (coordinate (K := K) r) =
      coordinate (K := L) r := by
  simp [coordinate]

theorem mapCoefficients_algebraMap (c : K) :
    mapCoefficients (K := K) (L := L) r (algebraMap K (TateDisk K r) c) =
      algebraMap L (TateDisk L r) (algebraMap K L c) := by
  let P : GaussPolynomial K r := Polynomial.C c
  change mapCoefficients (K := K) (L := L) r (P : TateDisk K r) = _
  rw [mapCoefficients_coe]
  exact congrArg ((↑) : GaussPolynomial L r → TateDisk L r) (Polynomial.map_C (algebraMap K L))

/-- Pull back a localized disk and extend its coefficients by an isometric field embedding. -/
def laurentExpandCoefficients (hm : 0 < m) : A₀ →+* A₁ :=
  let f := (algebraMap (TateDisk L r) A₁).comp
    ((mapCoefficients (K := K) (L := L) r).comp (TateDisk.expand K r m hm))
  have hUnit : IsUnit (f (coordinate (K := K) (r ^ m))) := by
    change IsUnit (algebraMap (TateDisk L r) A₁
      (mapCoefficients r (TateDisk.expand K r m hm (coordinate (K := K) (r ^ m)))))
    rw [expand_coordinate, map_pow, mapCoefficients_coordinate, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := A₁) (coordinate (K := L) r)).pow m
  IsLocalization.Away.lift (coordinate (K := K) (r ^ m)) hUnit

@[simp] theorem laurentExpandCoefficients_algebraMap (hm : 0 < m) (f : TateDisk K (r ^ m)) :
    laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm (algebraMap (TateDisk K (r ^ m)) A₀ f) =
      algebraMap (TateDisk L r) A₁ (mapCoefficients (K := K) (L := L) r (TateDisk.expand K r m hm f)) := by
  unfold laurentExpandCoefficients
  rw [IsLocalization.Away.lift_eq]
  rfl

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]

set_option maxHeartbeats 850000 in
/-- In the coefficient extension, one scalar root supplies the root of the
whole Laurent-log unit after a tame power pullback. -/
theorem exists_laurentLogRoot_of_scalarRoot (hm : 0 < m) (htame : ¬ p ∣ m)
    {u : A₀[X]} {c : Kˣ} (k : ℤ) {h : TateDisk K (r ^ m)} (hh : ‖h‖ < 1)
    (hu : u = Polynomial.C (algebraMap (TateDisk K (r ^ m)) A₀
      (algebraMap K (TateDisk K (r ^ m)) (c : K) * (1 + h)) *
        ((laurentCoordinate (K := K) (r ^ m) A₀ ^ k : A₀ˣ) : A₀)))
    {b : L} (hb : b ^ m = algebraMap K L (c : K)) :
    ∃ v : A₁[X], IsUnit v ∧ v ^ m =
      Polynomial.map (laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm) u := by
  let C₁ := algebraMap L (TateDisk L r)
  let i := algebraMap (TateDisk L r) A₁
  let e := (mapCoefficients (K := K) (L := L) r).comp (TateDisk.expand K r m hm)
  let f := laurentExpandCoefficients (K := K) (L := L) r m A₀ A₁ hm
  let T₀ := laurentCoordinate (K := K) (r ^ m) A₀
  let T₁ := laurentCoordinate (K := L) r A₁
  have hSmallNorm : ‖e h‖ < 1 := by
    have hIso : Isometry e :=
      (isometry_mapCoefficients (K := K) (L := L) r).comp (TateDisk.expand_isometry K r m hm)
    have he := hIso.dist_eq h 0
    rw [map_zero, dist_zero_right, dist_zero_right] at he
    rw [he]
    exact hh
  obtain ⟨w, hw, hwPow, _⟩ := exists_tame_principalUnit_root_on_disk htame hSmallNorm
  have hScalar (x : K) : e (algebraMap K (TateDisk K (r ^ m)) x) = C₁ (algebraMap K L x) := by
    change mapCoefficients (K := K) (L := L) r
      (TateDisk.expand K r m hm (algebraMap K (TateDisk K (r ^ m)) x)) = _
    rw [expand_scalar, mapCoefficients_algebraMap]
  have hT : Units.map f.toMonoidHom T₀ = T₁ ^ m := by
    apply Units.ext
    change f (T₀ : A₀) = ((T₁ ^ m : A₁ˣ) : A₁)
    simp only [T₀, T₁, f, laurentCoordinate_val, laurentExpandCoefficients_algebraMap,
      expand_coordinate, map_pow, mapCoefficients_coordinate, Units.val_pow_eq_pow_val]
  have hMono : (((T₁ ^ k : A₁ˣ) : A₁)) ^ m = f ((T₀ ^ k : A₀ˣ) : A₀) := by
    rw [← Units.val_pow_eq_pow_val]
    change (((T₁ ^ k) ^ m : A₁ˣ) : A₁) = ((Units.map f.toMonoidHom (T₀ ^ k) : A₁ˣ) : A₁)
    rw [map_zpow, hT, ← zpow_natCast (T₁ ^ k) m, zpow_comm, zpow_natCast]
  have hbU : IsUnit b := (isUnit_pow_iff hm.ne').mp (by rw [hb]; exact c.isUnit.map (algebraMap K L))
  have hConst : (i (C₁ b)) ^ m = i (C₁ (algebraMap K L (c : K))) := by
    rw [← map_pow i, ← map_pow C₁, hb]
  have hUnit : (i w) ^ m = i (1 + e h) := by
    rw [← map_pow i, hwPow]
  let a := algebraMap (TateDisk K (r ^ m)) A₀
    (algebraMap K (TateDisk K (r ^ m)) (c : K) * (1 + h))
  have hCore : i (C₁ (algebraMap K L (c : K))) * i (1 + e h) = f a := by
    have hFa : f a = i (e (algebraMap K (TateDisk K (r ^ m)) (c : K) * (1 + h))) :=
      laurentExpandCoefficients_algebraMap (K := K) (L := L) r m A₀ A₁ hm _
    rw [hFa, map_mul e, hScalar, map_add e, map_one e, map_mul i]
  refine ⟨Polynomial.C (i (C₁ b) * i w * ((T₁ ^ k : A₁ˣ) : A₁)),
    ((((hbU.map C₁).map i).mul (hw.map i)).mul (T₁ ^ k).isUnit).map Polynomial.C, ?_⟩
  change Polynomial.C (i (C₁ b) * i w * ((T₁ ^ k : A₁ˣ) : A₁)) ^ m = Polynomial.map f u
  rw [← map_pow Polynomial.C, mul_pow, mul_pow, hConst, hUnit, hCore, hMono, ← map_mul f,
    hu, Polynomial.map_C]

end TateDisk

end EValuesFactorization
