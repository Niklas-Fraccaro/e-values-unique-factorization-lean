import EValuesFactorization.TateDiskTaylor
import Mathlib.RingTheory.LaurentSeries

/-! Laurent and logarithmic Taylor embeddings for a fixed-radius disk. -/

noncomputable section

open scoped PowerSeries LaurentSeries

namespace EValuesFactorization.TateDisk

open Polynomial NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable (r : ℝ≥0) [Fact (0 < r)]

/-- The Taylor embedding of the disk, with Laurent series as codomain. -/
def powerToLaurentTaylor : TateDisk K r →+* K⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ K).comp (taylor r)

theorem powerToLaurentTaylor_injective : Function.Injective (powerToLaurentTaylor (K := K) r) :=
  HahnSeries.ofPowerSeries_injective.comp (taylor_injective r)

@[simp] theorem powerToLaurentTaylor_coordinate :
    powerToLaurentTaylor (K := K) r (coordinate r) = HahnSeries.single 1 1 := by
  let p : GaussPolynomial K r := Polynomial.X
  change HahnSeries.ofPowerSeries ℤ K (taylor r (p : TateDisk K r)) = _
  rw [taylor_coe]
  change HahnSeries.ofPowerSeries ℤ K (Polynomial.toPowerSeries (Polynomial.X : K[X])) = _
  rw [show Polynomial.toPowerSeries (Polynomial.X : K[X]) = PowerSeries.X from Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X]

private theorem isUnit_powerToLaurentTaylor_coordinate :
    IsUnit (powerToLaurentTaylor (K := K) r (coordinate r)) := by
  rw [powerToLaurentTaylor_coordinate, isUnit_iff_ne_zero]
  exact fun h => one_ne_zero (HahnSeries.single_eq_zero_iff.mp h)

section Laurent

variable (A : Type*) [CommRing A] [Algebra (TateDisk K r) A]
  [IsLocalization.Away (coordinate (K := K) r) A]

/-- The Laurent Taylor embedding extends the disk map after inverting the coordinate. -/
def laurentTaylor : A →+* K⸨X⸩ :=
  IsLocalization.Away.lift (coordinate (K := K) r)
    (isUnit_powerToLaurentTaylor_coordinate (K := K) r)

@[simp] theorem laurentTaylor_algebraMap (a : TateDisk K r) :
    laurentTaylor r A (algebraMap (TateDisk K r) A a) = powerToLaurentTaylor r a :=
  IsLocalization.Away.lift_eq _ _ a

theorem laurentTaylor_injective : Function.Injective (laurentTaylor (K := K) r A) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq (R := TateDisk K r) (S := A)
    (T := K⸨X⸩) (Submonoid.powers (coordinate (K := K) r)) (laurentTaylor r A)).mpr ?_
  intro a b
  constructor
  · exact congrArg (laurentTaylor r A)
  · intro h
    rw [laurentTaylor_algebraMap, laurentTaylor_algebraMap] at h
    exact congrArg (algebraMap (TateDisk K r) A) (powerToLaurentTaylor_injective r h)

/-- Adjoining the log variable gives an embedding into rational functions
over the Laurent series field. -/
def laurentLogTaylor : A[X] →+* RatFunc K⸨X⸩ :=
  (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩)).comp (Polynomial.mapRingHom (laurentTaylor r A))

theorem laurentLogTaylor_injective : Function.Injective (laurentLogTaylor (K := K) r A) :=
  (RatFunc.algebraMap_injective K⸨X⸩).comp
    (Polynomial.map_injective _ (laurentTaylor_injective r A))

@[simp] theorem laurentLogTaylor_X : laurentLogTaylor (K := K) r A Polynomial.X = RatFunc.X := by
  rw [laurentLogTaylor, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]

end Laurent

section PowerCover

private def exponentMultiply (m : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (m : ℤ)

private theorem exponentMultiply_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (exponentMultiply m) :=
  fun _ _ h => mul_left_cancel₀ (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne') h

/-- Formal Kummer pullback multiplies every Laurent exponent by the cover degree. -/
def formalLaurentExpand (K : Type*) [Field K] (m : ℕ) (hm : 0 < m) : K⸨X⸩ →+* K⸨X⸩ :=
  HahnSeries.embDomainRingHom (exponentMultiply m) (exponentMultiply_injective hm)
    (fun _ _ => Int.mul_le_mul_left (show (0 : ℤ) < m by exact_mod_cast hm))

@[simp] theorem formalLaurentExpand_coeff_mul {F : Type*} [Field F]
    (m : ℕ) (hm : 0 < m) (f : F⸨X⸩) (i : ℤ) :
    (formalLaurentExpand F m hm f).coeff ((m : ℤ) * i) = f.coeff i :=
  HahnSeries.embDomain_coeff

theorem formalLaurentExpand_coeff_notin_range {F : Type*} [Field F]
    (m : ℕ) (hm : 0 < m) (f : F⸨X⸩) {i : ℤ}
    (hi : i ∉ Set.range (fun j : ℤ => (m : ℤ) * j)) :
    (formalLaurentExpand F m hm f).coeff i = 0 :=
  HahnSeries.embDomain_notin_range hi

private theorem powerToLaurentTaylor_coeff (a : TateDisk K r) (i : ℤ) :
    (powerToLaurentTaylor r a).coeff i =
      if i < 0 then 0 else PowerSeries.coeff K i.natAbs (taylor r a) :=
  PowerSeries.coeff_coe (taylor r a) i

variable (m : ℕ) [Fact (0 < r ^ m)]

/-- Taking the Laurent Taylor series commutes with the fixed-radius power cover. -/
theorem powerToLaurentTaylor_expand (hm : 0 < m) (a : TateDisk K (r ^ m)) :
    powerToLaurentTaylor r (expand K r m hm a) =
      formalLaurentExpand K m hm (powerToLaurentTaylor (r ^ m) a) := by
  apply HahnSeries.ext
  funext i
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  by_cases hi : i ∈ Set.range (fun j : ℤ => (m : ℤ) * j)
  · obtain ⟨j, rfl⟩ := hi
    rw [formalLaurentExpand_coeff_mul, powerToLaurentTaylor_coeff, powerToLaurentTaylor_coeff]
    by_cases hj : j < 0
    · rw [if_pos (mul_neg_of_pos_of_neg hmZ hj), if_pos hj]
    · rw [if_neg (not_lt_of_ge (mul_nonneg hmZ.le (le_of_not_gt hj))), if_neg hj,
        Int.natAbs_mul, Int.natAbs_natCast, coeff_taylor_expand, if_pos (dvd_mul_right m _),
        Nat.mul_div_cancel_left _ hm]
  · rw [formalLaurentExpand_coeff_notin_range m hm _ hi, powerToLaurentTaylor_coeff]
    by_cases hj : i < 0
    · rw [if_pos hj]
    · have hDvd : ¬ m ∣ i.natAbs := by
        rintro ⟨j, hj'⟩
        apply hi
        refine ⟨(j : ℤ), ?_⟩
        calc
          (m : ℤ) * (j : ℤ) = ((m * j : ℕ) : ℤ) := (Int.natCast_mul m j).symm
          _ = (i.natAbs : ℤ) := congrArg ((↑) : ℕ → ℤ) hj'.symm
          _ = i := Int.natAbs_of_nonneg (le_of_not_gt hj)
      rw [if_neg hj, coeff_taylor_expand, if_neg hDvd]

variable (A B : Type*) [CommRing A] [CommRing B]
  [Algebra (TateDisk K (r ^ m)) A] [Algebra (TateDisk K r) B]
  [IsLocalization.Away (coordinate (K := K) (r ^ m)) A]
  [IsLocalization.Away (coordinate (K := K) r) B]

/-- The localized Taylor embedding intertwines analytic and formal Kummer pullback. -/
theorem laurentTaylor_comp_expand (hm : 0 < m) :
    (laurentTaylor r B).comp (laurentExpand (K := K) r m A B hm) =
      (formalLaurentExpand K m hm).comp (laurentTaylor (r ^ m) A) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coordinate (K := K) (r ^ m)))
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, laurentExpand_algebraMap, laurentTaylor_algebraMap]
  exact powerToLaurentTaylor_expand r m hm a

/-- Formal ramification acts on the Laurent coefficients of a rational function
and leaves its log variable fixed. -/
def formalRatFuncExpand (K : Type*) [Field K] (m : ℕ) (hm : 0 < m) :
    RatFunc K⸨X⸩ →+* RatFunc K⸨X⸩ :=
  IsFractionRing.lift (g := (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩)).comp
    (Polynomial.mapRingHom (formalLaurentExpand K m hm)))
    ((RatFunc.algebraMap_injective K⸨X⸩).comp
      (Polynomial.map_injective _ (formalLaurentExpand K m hm).injective))

@[simp] theorem formalRatFuncExpand_algebraMap {F : Type*} [Field F] (hm : 0 < m)
    (p : (F⸨X⸩)[X]) :
    formalRatFuncExpand F m hm (algebraMap (F⸨X⸩)[X] (RatFunc F⸨X⸩) p) =
      algebraMap (F⸨X⸩)[X] (RatFunc F⸨X⸩) (Polynomial.map (formalLaurentExpand F m hm) p) :=
  IsFractionRing.lift_algebraMap _ p

@[simp] theorem formalRatFuncExpand_X {F : Type*} [Field F] (hm : 0 < m) :
    formalRatFuncExpand F m hm RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, formalRatFuncExpand_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

/-- The polynomial transport of Laurent disk functions, with the log variable
fixed, agrees with formal ramification in the rational function field. -/
theorem laurentLogTaylor_expand (hm : 0 < m) (p : A[X]) :
    laurentLogTaylor r B (Polynomial.map (laurentExpand (K := K) r m A B hm) p) =
      formalRatFuncExpand K m hm (laurentLogTaylor (r ^ m) A p) := by
  change algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) _ =
    formalRatFuncExpand K m hm (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩) _)
  rw [formalRatFuncExpand_algebraMap]
  apply congrArg (algebraMap (K⸨X⸩)[X] (RatFunc K⸨X⸩))
  change Polynomial.map (laurentTaylor r B) (Polynomial.map (laurentExpand (K := K) r m A B hm) p) =
    Polynomial.map (formalLaurentExpand K m hm) (Polynomial.map (laurentTaylor (r ^ m) A) p)
  rw [Polynomial.map_map, Polynomial.map_map, laurentTaylor_comp_expand r m A B hm]

end PowerCover


end EValuesFactorization.TateDisk
