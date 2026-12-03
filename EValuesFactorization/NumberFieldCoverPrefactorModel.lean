import EValuesFactorization.ArithmeticLaurentRecognition
import EValuesFactorization.LaurentEulerDifferentialSpan
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A cleared Laurent Euler frame descends to one finite coefficient field. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit HahnSeries
open scoped LaurentSeries Matrix Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
  [Fintype ι] [DecidableEq ι]

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
private theorem exists_polynomial_over_coefficientField (F : IntermediateField ℚ K)
    (p : K[X]) (hp : ∀ j, p.coeff j ∈ F) : ∃ q : F[X], q.map F.toSubfield.subtype = p := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  exact fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩

/-- The original cleared equation, nilpotent residue, and invertible Laurent
frame have a model over one finite extension of the rationals. -/
theorem exists_numberFieldModel_of_clearedLaurentEuler
    (T : K[X]) (hT : T ≠ 0) (U : Matrix ι ι K[X])
    (Y : (Matrix ι ι K⸨X⸩)ˣ) (M : Matrix ι ι K) (hNil : IsNilpotent M)
    (hY : algebraMap K[X] K⸨X⸩ T • (Y.val.map laurentEuler +
      Y.val * (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M) = (algebraMap K[X] K⸨X⸩).mapMatrix U * Y.val) :
    ∃ (F : IntermediateField ℚ K) (T' : F[X]) (U' : Matrix ι ι F[X])
      (Y' : (Matrix ι ι F⸨X⸩)ˣ) (M' : Matrix ι ι F),
      FiniteDimensional ℚ F ∧ T'.map F.toSubfield.subtype = T ∧
      (∀ i j, (U' i j).map F.toSubfield.subtype = U i j) ∧
      (laurentSeriesMap F.toSubfield.subtype).mapMatrix Y'.val = Y.val ∧
      F.toSubfield.subtype.mapMatrix M' = M ∧ IsNilpotent M' ∧
      algebraMap F[X] F⸨X⸩ T' • (Y'.val.map laurentEuler +
        Y'.val * (HahnSeries.C : F →+* F⸨X⸩).mapMatrix M') =
          (algebraMap F[X] F⸨X⸩).mapMatrix U' * Y'.val := by
  obtain ⟨W, hWfin, hW, hWY⟩ := exists_laurentDifferentialSpan_of_clearedEuler T hT U Y.val M hY
  letI : FiniteDimensional (RatFunc K) W := hWfin
  obtain ⟨G, hG, hYCoeff⟩ := exists_finiteCoefficientField_of_laurentDifferentialSpan W hW
    (fun ij : ι × ι => Y.val ij.1 ij.2) (fun ij => hWY ij.1 ij.2)
  let p : Option (Sum (ι × ι) (ι × ι)) → K[X]
    | none => T
    | some (.inl ij) => U ij.1 ij.2
    | some (.inr ij) => Polynomial.C (M ij.1 ij.2)
  obtain ⟨F, hF, hGF, hp⟩ := stage26_finite_coefficient_field_enlarge_polynomials G hG p
  let e := F.toSubfield.subtype
  obtain ⟨T', hT'⟩ := exists_polynomial_over_coefficientField F T (hp none)
  have hU (i j : ι) : ∃ v : F[X], v.map e = U i j :=
    exists_polynomial_over_coefficientField F (U i j) (hp (some (.inl (i, j))))
  choose U' hU' using hU
  let M' : Matrix ι ι F := fun i j => ⟨M i j, by
    simpa only [p, Polynomial.coeff_C_zero] using hp (some (.inr (i, j))) 0⟩
  have hM' : e.mapMatrix M' = M := Matrix.ext fun _ _ => rfl
  obtain ⟨r, hr⟩ := hNil
  have hNil' : IsNilpotent (M' : Matrix ι ι F) := by
    refine ⟨r, ?_⟩
    have h := (map_pow e.mapMatrix M' r).trans ((congrArg (· ^ r) hM').trans hr)
    rw [← map_zero e.mapMatrix] at h
    exact Matrix.ext fun i j => e.injective (congrArg (fun A : Matrix ι ι K => A i j) h)
  have hEntry (i j : ι) : ∃ v : F⸨X⸩, laurentSeriesMap e v = Y.val i j :=
    exists_laurentSeries_over_coefficientField F (Y.val i j) (fun n => hGF (hYCoeff (i, j) n))
  choose z hz using hEntry
  let Z : Matrix ι ι F⸨X⸩ := z
  let φ := laurentSeriesMap e
  have hZ' : φ.mapMatrix Z = Y.val := Matrix.ext hz
  have hUnit : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    have hzero : φ Z.det = 0 := (congrArg φ hz).trans (map_zero φ)
    have hdet : Y.val.det = 0 := calc
      _ = (φ.mapMatrix Z).det := congrArg Matrix.det hZ'.symm
      _ = φ Z.det := (φ.map_det Z).symm
      _ = 0 := hzero
    exact ((Matrix.isUnit_iff_isUnit_det Y.val).mp Y.isUnit).ne_zero hdet
  let Y' : (Matrix ι ι F⸨X⸩)ˣ := hUnit.unit
  have hY' : φ.mapMatrix Y'.val = Y.val := by rw [hUnit.unit_spec, hZ']
  refine ⟨F, T', U', Y', M', hF, hT', hU', hY', hM', hNil', ?_⟩
  have hP (f : F[X]) : φ (algebraMap F[X] F⸨X⸩ f) = algebraMap K[X] K⸨X⸩ (f.map e) :=
    laurentSeriesMap_polynomial e f
  have hTMap := (hP T').trans (congrArg (algebraMap K[X] K⸨X⸩) hT')
  have hUMap : φ.mapMatrix ((algebraMap F[X] F⸨X⸩).mapMatrix U') =
      (algebraMap K[X] K⸨X⸩).mapMatrix U := Matrix.ext fun i j =>
    (hP (U' i j)).trans (congrArg (algebraMap K[X] K⸨X⸩) (hU' i j))
  have hEulerMap : φ.mapMatrix (Y'.val.map laurentEuler) = Y.val.map laurentEuler :=
    Matrix.ext fun i j => (laurentSeriesMap_euler e (Y'.val i j)).trans
      (congrArg laurentEuler (congrArg (fun A : Matrix ι ι K⸨X⸩ => A i j) hY'))
  have hCMap : φ.mapMatrix ((HahnSeries.C : F →+* F⸨X⸩).mapMatrix M') =
      (HahnSeries.C : K →+* K⸨X⸩).mapMatrix M := Matrix.ext fun i j => laurentSeriesMap_C e (M' i j)
  have hSmul (x : F⸨X⸩) (V : Matrix ι ι F⸨X⸩) : φ.mapMatrix (x • V) = φ x • φ.mapMatrix V :=
    Matrix.ext fun i j => map_mul φ _ _
  apply (show Function.Injective (φ.mapMatrix (m := ι)) from fun V V' h =>
    Matrix.ext fun i j => (laurentSeriesMap_injective e) (congrArg (fun A : Matrix ι ι K⸨X⸩ => A i j) h))
  rw [hSmul, hTMap, map_add, hEulerMap, map_mul, hY', hCMap, map_mul, hUMap, hY']
  exact hY

end EValuesFactorization
