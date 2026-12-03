import EValuesFactorization.ArithmeticLaurentRecognition
import EValuesFactorization.FormalCoverFieldMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A formal Laurent–log unit frame can be restricted to its coefficient field. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Algebra ℚ k] [Fintype ι] [DecidableEq ι]

/-- Every column, and the invertibility of the full Laurent–log frame,
are retained when restricting the coefficients to the given subfield. -/
theorem exists_logLaurentMatrixUnit_over_coefficientField (F : IntermediateField ℚ k)
    (Y : (Matrix ι ι (LaurentSeries k)[X])ˣ)
    (hCoeff : ∀ i j d n, ((Y.val i j).coeff d).coeff n ∈ F) :
    ∃ Z : (Matrix ι ι (LaurentSeries F)[X])ˣ,
      (stage38_logMap F.toSubfield.subtype).mapMatrix Z.val = Y.val := by
  let e := F.toSubfield.subtype
  let eL := stage38_laurentMap e
  let φ := stage38_logMap e
  have heL : Function.Injective eL := by
    intro x y he
    apply HahnSeries.ext
    funext n
    apply e.injective
    simpa only [eL, stage38_laurentMap_coeff] using congrArg (fun z : LaurentSeries k => z.coeff n) he
  have hEntry (i j : ι) : ∃ f : (LaurentSeries F)[X], φ f = Y.val i j := by
    apply (Polynomial.mem_lifts (Y.val i j)).mp
    apply (Polynomial.lifts_iff_coeff_lifts (Y.val i j)).mpr
    intro d
    obtain ⟨f, hf⟩ :=
      exists_laurentSeries_over_coefficientField F ((Y.val i j).coeff d) (hCoeff i j d)
    refine ⟨f, ?_⟩
    have he : eL f = laurentSeriesMap e f := rfl
    exact he.trans hf
  choose z hz using hEntry
  let M : Matrix ι ι (LaurentSeries F)[X] := z
  have hM : φ.mapMatrix M = Y.val := Matrix.ext hz
  have hDet : IsUnit M.det := by
    apply (Polynomial.isUnit_iff_degree_eq_zero).mpr
    have h := (Matrix.isUnit_iff_isUnit_det Y.val).mp Y.isUnit
    rw [← hM, ← RingHom.map_det, Polynomial.isUnit_iff_degree_eq_zero] at h
    change (M.det.map eL).degree = 0 at h
    rwa [Polynomial.degree_map_eq_of_injective heL] at h
  have hUnit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hDet
  exact ⟨hUnit.unit, (congrArg φ.mapMatrix hUnit.unit_spec).trans hM⟩

/-- A Laurent polynomial whose coefficients lie in the subfield lifts
with its literal finite support and exponent indices. -/
theorem exists_laurentPolynomial_over_coefficientField (F : IntermediateField ℚ k)
    (f : LaurentPolynomial k) (hCoeff : ∀ n : ℤ, f n ∈ F) :
    ∃ g : LaurentPolynomial F, mapLaurentPolynomialCoefficients F.toSubfield.subtype g = f := by
  classical
  let g : LaurentPolynomial F := Finsupp.onFinset f.support (fun n => ⟨f n, hCoeff n⟩) fun n hn =>
    Finsupp.mem_support_iff.mpr fun hz => hn (Subtype.ext hz)
  refine ⟨g, Finsupp.ext fun n => ?_⟩
  simp only [mapLaurentPolynomialCoefficients_apply, g, Finsupp.onFinset_apply]
  rfl

/-- The two formal Laurent–log frames, the Laurent connection, and both
sets of constant local data lie in a single finite number field. -/
theorem exists_commonFiniteCoverCoefficientField [Algebra.IsAlgebraic ℚ k]
    (F₀ Finf : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] [FiniteDimensional ℚ Finf]
    (A : Matrix ι ι (LaurentPolynomial k)) (Y₀ Yinf : Matrix ι ι (LaurentSeries k)[X])
    (phase : ι → k) (ζ₀ ζinf : kˣ)
    (h₀ : ∀ i j d n, ((Y₀ i j).coeff d).coeff n ∈ F₀)
    (hInf : ∀ i j d n, ((Yinf i j).coeff d).coeff n ∈ Finf) :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧
      (∀ i j n, A i j n ∈ F) ∧ (∀ j, phase j ∈ F) ∧
      (ζ₀ : k) ∈ F ∧ (ζinf : k) ∈ F ∧
      (∀ i j d n, ((Y₀ i j).coeff d).coeff n ∈ F) ∧
      (∀ i j d n, ((Yinf i j).coeff d).coeff n ∈ F) := by
  classical
  let base := F₀ ⊔ Finf
  let terms := (Finset.univ : Finset (ι × ι)).biUnion fun ij =>
    (A ij.1 ij.2).support.image (A ij.1 ij.2)
  let s := insert (ζ₀ : k) (insert (ζinf : k) (Finset.univ.image phase ∪ terms))
  obtain ⟨F, hF, hbase, hPoly⟩ :=
    stage26_finite_coefficient_field_enlarge_polynomials base
      (IntermediateField.finiteDimensional_sup F₀ Finf) (fun u : s => Polynomial.C u.val)
  have hs (c : k) (hc : c ∈ s) : c ∈ F := by
    simpa only [Polynomial.coeff_C_zero] using hPoly ⟨c, hc⟩ 0
  refine ⟨F, hF, ?_, ?_, hs _ (Finset.mem_insert_self _ _),
    hs _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), ?_, ?_⟩
  · intro i j n
    by_cases hn : n ∈ (A i j).support
    · apply hs
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩)
    · rw [Finsupp.not_mem_support_iff.mp hn]
      exact F.zero_mem
  · intro j
    apply hs
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · have hF₀ : F₀ ≤ F := le_sup_left.trans hbase
    exact fun i j d n => hF₀ (h₀ i j d n)
  · have hFinf : Finf ≤ F := le_sup_right.trans hbase
    exact fun i j d n => hFinf (hInf i j d n)

end EValuesFactorization
