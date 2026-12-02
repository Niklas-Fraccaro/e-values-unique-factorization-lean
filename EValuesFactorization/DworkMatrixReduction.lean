import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Divisibility.Units

/-! Determinant descent for the matrix factorization over an integral Gauss ring. -/

noncomputable section

namespace EValuesFactorization

variable {R A S ι : Type*} [CommRing R] [CommRing A] [CommRing S] [Fintype ι] [DecidableEq ι]

private def scaleRowMatrix (a : R) (i : ι) : Matrix ι ι R :=
  Matrix.diagonal fun j => if j = i then a else 1

private theorem det_scaleRowMatrix (a : R) (i : ι) : (scaleRowMatrix a i).det = a := by
  simp [scaleRowMatrix, Matrix.det_diagonal]

/-- Dividing one divisible row gives a matrix whose determinant times the
divisor is the original determinant. The division is valid over the source
ring even when the divisor becomes a unit only in a larger ring. -/
theorem exists_matrix_dividedRow (M : Matrix ι ι R) (a : R) (i : ι)
    (hRow : ∀ j, a ∣ M i j) :
    ∃ B : Matrix ι ι R, M = Matrix.diagonal (fun j => if j = i then a else 1) * B ∧
      M.det = a * B.det := by
  choose b hb using hRow
  let B : Matrix ι ι R := fun k j => if k = i then b j else M k j
  have hM : M = scaleRowMatrix a i * B := by
    ext k j
    rw [scaleRowMatrix, Matrix.diagonal_mul]
    by_cases h : k = i
    · subst k
      simpa only [B, if_pos rfl] using hb j
    · simp [B, h]
  refine ⟨B, hM, ?_⟩
  rw [hM, Matrix.det_mul, det_scaleRowMatrix]

/-- Reduction and division of a dependent row give a finite determinant
descent. A nonzero determinant survives in the residue ring after extracting
a matrix unit over the ring where the uniformizer is invertible. -/
theorem exists_unit_mul_matrix_of_piSeparated
    (incl : R →+* A) (red : R →+* S) (π : R) (hπ : IsUnit (incl π))
    (hKernel : ∀ a : R, red a = 0 → π ∣ a)
    (hRowReduction : ∀ M : Matrix ι ι R, red M.det = 0 →
      ∃ (V : (Matrix ι ι R)ˣ) (i : ι), ∀ j, red (((V : Matrix ι ι R) * M) i j) = 0)
    (hSeparated : ∀ a : R, a ≠ 0 → ∃ n : ℕ, ¬π ^ n ∣ a)
    (H : Matrix ι ι R) (hH : H.det ≠ 0) :
    ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι R), red L.det ≠ 0 ∧
      incl.mapMatrix H = (U : Matrix ι ι A) * incl.mapMatrix L := by
  let I : Matrix ι ι R →+* Matrix ι ι A := incl.mapMatrix
  have hInduct (n : ℕ) (M : Matrix ι ι R) (hM : ¬π ^ n ∣ M.det) :
      ∃ (U : (Matrix ι ι A)ˣ) (L : Matrix ι ι R), red L.det ≠ 0 ∧
        I M = (U : Matrix ι ι A) * I L := by
    induction n generalizing M with
    | zero => exact (hM (by simp)).elim
    | succ n ih =>
      by_cases hRed : red M.det = 0
      · obtain ⟨V, i, hRow⟩ := hRowReduction M hRed
        let V₀ : Matrix ι ι R := V
        obtain ⟨B, hB, hDet⟩ := exists_matrix_dividedRow (V₀ * M) π i (fun j => hKernel _ (hRow j))
        have hV : IsUnit V₀.det := Matrix.isUnits_det_units V
        have hSmall : ¬π ^ n ∣ B.det := by
          intro h
          apply hM
          rw [← hV.dvd_mul_left, ← Matrix.det_mul, hDet, pow_succ']
          exact mul_dvd_mul_left _ h
        obtain ⟨U, L, hL, hBL⟩ := ih B hSmall
        have hD : IsUnit (I (scaleRowMatrix π i)) := by
          apply (Matrix.isUnit_iff_isUnit_det _).mpr
          change IsUnit (incl.mapMatrix (scaleRowMatrix π i)).det
          rw [← incl.map_det, det_scaleRowMatrix]
          exact hπ
        obtain ⟨D, hD⟩ := hD
        let W := Units.map I.toMonoidHom V
        let W₀ : Matrix ι ι A := W
        let Wi : Matrix ι ι A := ↑W⁻¹
        let D₀ : Matrix ι ι A := D
        let U₀ : Matrix ι ι A := U
        change V₀ * M = scaleRowMatrix π i * B at hB
        change D₀ = I (scaleRowMatrix π i) at hD
        have hProd : W₀ * I M = D₀ * I B := by
          change I V₀ * I M = D₀ * I B
          rw [← I.map_mul, hB, I.map_mul, ← hD]
        have hWW : Wi * W₀ = 1 := W.inv_mul
        refine ⟨W⁻¹ * D * U, L, hL, ?_⟩
        change I M = (Wi * D₀ * U₀) * I L
        rw [mul_assoc, mul_assoc, ← hBL, ← hProd, ← mul_assoc, hWW, one_mul]
      · exact ⟨1, M, hRed, by rw [Units.val_one, one_mul]⟩
  obtain ⟨n, hn⟩ := hSeparated H.det hH
  exact hInduct n H hn

end EValuesFactorization
