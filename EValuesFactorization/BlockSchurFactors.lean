import WideE.BlockSchurDiagonal

/-! Schur complements recover both unitriangular factors on the leading-minor open. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Matrix

variable {R S ι β : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-- The upper entries of the successive Schur complements record the product
of the block-diagonal and upper factors. -/
def blockSchurUpper (w : ι → β) (M : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => if h : w i ≤ w j then
    schurComplementAt M (fun t => w t < w i) ⟨i, lt_irrefl _⟩ ⟨j, not_lt.mpr h⟩
    else 0

/-- Extraction is regular in a localization where the leading determinants
have become units, and it commutes with specialization from that localization. -/
theorem blockSchurUpper_map (w : ι → β) (f : R →+* S) (M : Matrix ι ι R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => w j < w i) (fun j => w j < w i)).det) :
    (blockSchurUpper w M).map f = blockSchurUpper w (M.map f) := by
  ext i j
  simp only [Matrix.map_apply, blockSchurUpper, Matrix.of_apply]
  by_cases h : w i ≤ w j
  · simp only [dif_pos h]
    exact congrArg (fun N : Matrix {t // ¬w t < w i} {t // ¬w t < w i} S =>
      N ⟨i, lt_irrefl _⟩ ⟨j, not_lt.mpr h⟩) (schurComplementAt_map f M _ (hM i))
  · simp only [dif_neg h, map_zero]

set_option maxHeartbeats 1000000 in
/-- The upper Schur coordinates recover the upper half of a block LDU
factorization over any commutative ring. -/
theorem blockSchurUpper_mul (w : ι → β) (L D U : Matrix ι ι R)
    (hL : L.BlockTriangular (OrderDual.toDual ∘ w))
    (hL₁ : ∀ i j, w i = w j → L i j = (1 : Matrix ι ι R) i j)
    (hD : ∀ i j, w i ≠ w j → D i j = 0)
    (hU : U.BlockTriangular w)
    (hLdet : IsUnit L.det) (hDdet : IsUnit D.det) (hUdet : IsUnit U.det) :
    blockSchurUpper w (L * D * U) = D * U := by
  classical
  ext i j
  simp only [blockSchurUpper, Matrix.of_apply]
  by_cases h : w i ≤ w j
  · simp only [dif_pos h]
    let p (l : ι) := w l < w i
    let q (l : ι) := ¬p l
    have hpq (r : Subtype p) (s : Subtype q) : w r.val < w s.val :=
      lt_of_lt_of_le r.prop (le_of_not_gt s.prop)
    have hLp : L.toBlock p q = 0 := Matrix.ext fun r s => hL (i := r.val) (j := s.val) (hpq r s)
    have hDp : D.toBlock p q = 0 := Matrix.ext fun r s => hD _ _ (ne_of_lt (hpq r s))
    have hDq : D.toBlock q p = 0 := Matrix.ext fun r s => hD _ _ (ne_of_gt (hpq s r))
    have hUp : U.toBlock q p = 0 := Matrix.ext fun r s => hU (hpq s r)
    have hLdet' := prefixDet_isUnit_of_lowerBlockTriangular w L hL hLdet (w i)
    have hDdet' := prefixDet_isUnit_of_blockTriangular w D
      (fun r s hrs => hD r s (ne_of_gt hrs)) hDdet (w i)
    have hUdet' := prefixDet_isUnit_of_blockTriangular w U hU hUdet (w i)
    let I : Subtype q := ⟨i, lt_irrefl _⟩
    let J : Subtype q := ⟨j, not_lt.mpr h⟩
    change schurComplementAt (L * D * U) p I J = _
    rw [schurComplementAt_mul _ _ _ p hLp hDp hDq hUp hLdet' hDdet' hUdet', mul_assoc]
    have hRow (s : Subtype q) : L.toBlock q q I s = (1 : Matrix (Subtype q) (Subtype q) R) I s := by
      have hs : w i ≤ w s.val := le_of_not_gt s.prop
      rcases hs.eq_or_lt with hEq | hLt
      · rw [Matrix.toBlock_apply, hL₁ _ _ hEq]
        by_cases hs : I = s
        · subst s
          simp [I]
        · rw [Matrix.one_apply_ne hs, Matrix.one_apply_ne (fun e => hs (Subtype.ext e))]
      · rw [Matrix.toBlock_apply, hL (i := i) (j := s.val) hLt, Matrix.one_apply_ne]
        intro hs
        exact (ne_of_lt hLt) (congrArg (fun x : Subtype q => w x.val) hs)
    have hDU : D.toBlock q q * U.toBlock q q = (D * U).toBlock q q := by
      rw [Matrix.toBlock_mul_eq_add _ p _, hDq, Matrix.zero_mul, zero_add]
    calc
      (L.toBlock q q * (D.toBlock q q * U.toBlock q q)) I J =
          ((1 : Matrix (Subtype q) (Subtype q) R) * (D.toBlock q q * U.toBlock q q)) I J := by
        exact Finset.sum_congr rfl fun s _ => congrArg (· * (D.toBlock q q * U.toBlock q q) s J) (hRow s)
      _ = (D * U) i j := by rw [Matrix.one_mul, hDU]; rfl
  · simp only [dif_neg h]
    symm
    exact Matrix.BlockTriangular.mul (fun r s hrs => hD r s (ne_of_gt hrs)) hU (lt_of_not_ge h)

/-- The corresponding lower coordinates are obtained by reversing the
factorization with transpose. -/
def blockSchurLower (w : ι → β) (M : Matrix ι ι R) : Matrix ι ι R :=
  (blockSchurUpper w M.transpose).transpose

theorem blockSchurLower_map (w : ι → β) (f : R →+* S) (M : Matrix ι ι R)
    (hM : ∀ i, IsUnit (M.toBlock (fun j => w j < w i) (fun j => w j < w i)).det) :
    (blockSchurLower w M).map f = blockSchurLower w (M.map f) := by
  have hM' (i : ι) : IsUnit (M.transpose.toBlock (fun j => w j < w i) (fun j => w j < w i)).det := by
    change IsUnit ((M.toBlock (fun j => w j < w i) (fun j => w j < w i)).transpose).det
    rw [Matrix.det_transpose]
    exact hM i
  rw [blockSchurLower, blockSchurLower, Matrix.transpose_map, blockSchurUpper_map _ _ _ hM',
    Matrix.transpose_map]

theorem blockSchurLower_mul (w : ι → β) (L D U : Matrix ι ι R)
    (hL : L.BlockTriangular (OrderDual.toDual ∘ w)) (hD : ∀ i j, w i ≠ w j → D i j = 0)
    (hU : U.BlockTriangular w)
    (hU₁ : ∀ i j, w i = w j → U i j = (1 : Matrix ι ι R) i j)
    (hLdet : IsUnit L.det) (hDdet : IsUnit D.det) (hUdet : IsUnit U.det) :
    blockSchurLower w (L * D * U) = L * D := by
  rw [blockSchurLower, Matrix.transpose_mul, Matrix.transpose_mul, ← mul_assoc]
  rw [blockSchurUpper_mul w U.transpose D.transpose L.transpose
    (fun _ _ h => hU h) (fun i j h => by
      change U j i = (1 : Matrix ι ι R) i j
      rw [hU₁ j i h.symm]
      simp only [Matrix.one_apply, eq_comm]) (fun i j h => hD j i (Ne.symm h))
    (fun _ _ h => hL h) (Matrix.isUnit_det_transpose _ hUdet)
    (Matrix.isUnit_det_transpose _ hDdet) (Matrix.isUnit_det_transpose _ hLdet),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

end

end EValuesFactorization
