import WideE.BigCellCentralizer
import WideE.HopfLieMatrix

/-! The leading-minor open is constant on opposite Borel double cosets. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k ι β : Type*} [Field k] [Fintype ι] [DecidableEq ι] [LinearOrder β]

local notation "Mat" => Matrix ι ι k

/-- Left lower and right upper block factors multiply the leading-minor
product by their own leading-minor products. -/
theorem blockLeadingDetProduct_mul_oppositeBlocks (w : ι → β) (L M R : Mat)
    (hL : L.BlockTriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ)) (hR : R.BlockTriangular w) :
    blockLeadingDetProduct w (L * M * R) =
      blockLeadingDetProduct w L * blockLeadingDetProduct w M * blockLeadingDetProduct w R := by
  unfold blockLeadingDetProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let p (j : ι) := w j < w i
  have hLo : L.toBlock p (fun j => ¬p j) = 0 := by
    apply Matrix.ext
    intro r s
    refine hL (i := r.val) (j := s.val) ?_
    change w r.val < w s.val
    exact lt_of_lt_of_le r.prop (le_of_not_gt s.prop)
  have hUp : R.toBlock (fun j => ¬p j) p = 0 := by
    apply Matrix.ext
    intro r s
    exact hR (i := r.val) (j := s.val) (lt_of_lt_of_le s.prop (le_of_not_gt r.prop))
  change (((L * M) * R).toBlock p p).det = (L.toBlock p p).det * (M.toBlock p p).det * (R.toBlock p p).det
  simp only [Matrix.toBlock_mul_eq_add p p p, hLo, hUp, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, Matrix.det_mul]

variable {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Membership in the actual big cell is invariant under left lower and
right upper Borel multiplication. -/
theorem blockLeadingDetProduct_ne_zero_iff_oppositeBorel
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (l m r : H →ₐ[k] k)
    (hL : (U.val.map l).BlockTriangular (OrderDual.toDual ∘ w : ι → βᵒᵈ))
    (hR : (U.val.map r).BlockTriangular w) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    (l * m * r) (blockLeadingDetProduct w U.val) ≠ 0 ↔
      m (blockLeadingDetProduct w U.val) ≠ 0 := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let π := hopfPointMatrix (A := k) U hΔ hε
  have hMul (p q : H →ₐ[k] k) : U.val.map (p * q) = U.val.map p * U.val.map q :=
    congrArg Units.val (map_mul π p q)
  have hl : blockLeadingDetProduct w (U.val.map l) ≠ 0 := by
    unfold blockLeadingDetProduct
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (prefixDet_isUnit_of_lowerBlockTriangular w _ hL (Matrix.isUnits_det_units (π l)) (w i)).ne_zero
  have hr : blockLeadingDetProduct w (U.val.map r) ≠ 0 := by
    unfold blockLeadingDetProduct
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      (prefixDet_isUnit_of_blockTriangular w _ hR (Matrix.isUnits_det_units (π r)) (w i)).ne_zero
  change ((l * m * r).toRingHom (blockLeadingDetProduct w U.val) ≠ 0) ↔
    m.toRingHom (blockLeadingDetProduct w U.val) ≠ 0
  rw [blockLeadingDetProduct_map, blockLeadingDetProduct_map]
  change blockLeadingDetProduct w (U.val.map (l * m * r)) ≠ 0 ↔ _
  rw [hMul, hMul, blockLeadingDetProduct_mul_oppositeBlocks w _ _ _ hL hR]
  simp [mul_ne_zero_iff, hl, hr]

end

end EValuesFactorization
