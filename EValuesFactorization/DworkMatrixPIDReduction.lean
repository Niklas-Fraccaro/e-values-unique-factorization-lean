import EValuesFactorization.DworkMatrixReduction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis

/-! A singular matrix over a PID has a zero row after a unimodular left multiplier. -/

noncomputable section

open Matrix

namespace EValuesFactorization

variable {R A S ι : Type*} [CommRing R] [CommRing A] [CommRing S] [IsDomain S]
  [IsPrincipalIdealRing S] [Fintype ι] [DecidableEq ι]

/-- A singular matrix over a PID admits a primitive row dependence, already
completed to an invertible matrix. Smith normal form of the column image
supplies the ambient basis whose unused coordinate vanishes on the image. -/
theorem exists_matrixUnit_mul_row_eq_zero_of_det_eq_zero (M : Matrix ι ι S) (hM : M.det = 0) :
    ∃ (V : (Matrix ι ι S)ˣ) (i : ι), ∀ j, ((V : Matrix ι ι S) * M) i j = 0 := by
  let b₀ := Pi.basisFun S ι
  let N := LinearMap.range M.mulVecLin
  obtain ⟨n, snf⟩ := N.smithNormalForm b₀
  let V : Matrix ι ι S := snf.bM.toMatrix b₀
  have hCoordinates (X : Matrix ι ι S) (i j : ι) :
      (V * X) i j = snf.bM.repr (fun k => X k j) i := by
    let c : ι → S := fun k => X k j
    have h : V *ᵥ (b₀.repr c : ι → S) = (snf.bM.repr c : ι → S) :=
      b₀.toMatrix_mulVec_repr snf.bM c
    have hc : (b₀.repr c : ι → S) = c := funext (Pi.basisFun_repr S ι c)
    rw [hc] at h
    exact congrFun h i
  have hNotSurj : ¬Function.Surjective snf.f := by
    intro hSurj
    let e := Equiv.ofBijective snf.f ⟨snf.f.injective, hSurj⟩
    have hImage (k : Fin n) : ∃ v, M.mulVecLin v = (snf.bN k : N).val := (snf.bN k).property
    choose v hv using hImage
    let B : Matrix ι ι S := fun i j => v (e.symm j) i
    let a : ι → S := fun j => snf.a (e.symm j)
    have hDiag : V * (M * B) = Matrix.diagonal a := by
      ext i j
      have hCol : (fun k => (M * B) k j) = (snf.bN (e.symm j) : N).val := hv (e.symm j)
      have hIndex : snf.f (e.symm j) = j := e.apply_symm_apply j
      rw [hCoordinates, hCol, snf.snf, map_smul, Basis.repr_self, hIndex, Matrix.diagonal_apply]
      by_cases h : i = j <;> simp [h, a, Finsupp.single_apply, eq_comm]
    have hNZ (k : Fin n) : snf.a k ≠ 0 := by
      intro h
      apply snf.bN.ne_zero k
      apply Subtype.ext
      change (snf.bN k : N).val = (0 : ι → S)
      rw [snf.snf, h, zero_smul]
    have hDet : (Matrix.diagonal a).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hNZ (e.symm j)
    apply hDet
    rw [← hDiag, Matrix.det_mul, Matrix.det_mul, hM, zero_mul, mul_zero]
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range snf.f := by
    simpa [Function.Surjective, Set.mem_range] using hNotSurj
  letI : Invertible V := snf.bM.invertibleToMatrix b₀
  obtain ⟨U, hU⟩ : IsUnit V := isUnit_of_invertible V
  refine ⟨U, i, fun j => ?_⟩
  rw [hU, hCoordinates]
  have hCol : (fun k => M k j) ∈ N := by
    refine ⟨Pi.single j 1, ?_⟩
    change M *ᵥ Pi.single j 1 = fun k => M k j
    exact Matrix.mulVec_single_one _ _
  exact snf.repr_eq_zero_of_nmem_range ⟨_, hCol⟩ hi

/-- Surjective reduction and lifting scalar units lift the unimodular row
operation from the residue PID to the integral ring. -/
theorem exists_matrixUnit_mul_row_eq_zero_of_reduction_det_eq_zero
    (red : R →+* S) (hSurj : Function.Surjective red)
    (hUnits : ∀ a : R, IsUnit (red a) → IsUnit a)
    (M : Matrix ι ι R) (hM : red M.det = 0) :
    ∃ (V : (Matrix ι ι R)ˣ) (i : ι), ∀ j, red (((V : Matrix ι ι R) * M) i j) = 0 := by
  have hDet : (red.mapMatrix M).det = 0 := (red.map_det M).symm.trans hM
  obtain ⟨W, i, hRow⟩ := exists_matrixUnit_mul_row_eq_zero_of_det_eq_zero (red.mapMatrix M) hDet
  let W₀ : Matrix ι ι S := W
  have hEntry (k j : ι) : ∃ a : R, red a = W₀ k j := hSurj (W₀ k j)
  choose v hV using hEntry
  let V : Matrix ι ι R := v
  have hMap : red.mapMatrix V = W₀ := Matrix.ext hV
  have hDetV : IsUnit (red V.det) := by
    rw [red.map_det, hMap]
    exact Matrix.isUnits_det_units W
  obtain ⟨U, hU⟩ : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (hUnits _ hDetV)
  refine ⟨U, i, fun j => ?_⟩
  have hProd : red.mapMatrix (V * M) = W₀ * red.mapMatrix M := by rw [map_mul, hMap]
  rw [hU]
  change (red.mapMatrix (V * M)) i j = 0
  rw [hProd]
  exact hRow j

/-- Determinant descent over an integral ring with principal residue domain. -/
theorem exists_unit_mul_matrix_of_pidReduction
    (incl : R →+* A) (red : R →+* S) (π : R) (hπ : IsUnit (incl π))
    (hSurj : Function.Surjective red) (hUnits : ∀ a : R, IsUnit (red a) → IsUnit a)
    (hKernel : ∀ a : R, red a = 0 → π ∣ a)
    (hSeparated : ∀ a : R, a ≠ 0 → ∃ n : ℕ, ¬π ^ n ∣ a)
    (H : Matrix ι ι R) (hH : H.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι R), red L.det ≠ 0 ∧
      incl.mapMatrix H = (U : Matrix ι ι A) * incl.mapMatrix L :=
  exists_unit_mul_matrix_of_piSeparated incl red π hπ hKernel
    (exists_matrixUnit_mul_row_eq_zero_of_reduction_det_eq_zero red hSurj hUnits) hSeparated H hH

end EValuesFactorization
