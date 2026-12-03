import EValuesFactorization.BlockUnitriangularSubgroup
import WideE.HopfAdjointLieEquiv

/-! Negating the principal weights interchanges the actual upper and lower block subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k

private theorem weight_sum_eq_zero_of_cartanFlip
    (w : ι → ℤ) (M : Mat)
    (hM : M * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * M)
    (i j : ι) (hij : M i j ≠ 0) : w i + w j = 0 := by
  have h := congrArg (fun M : Mat => M i j) hM
  change (M * Matrix.diagonal (fun i => (w i : k))) i j =
    (-Matrix.diagonal (fun i => (w i : k)) * M) i j at h
  rw [Matrix.mul_diagonal, neg_mul, Matrix.neg_apply, Matrix.diagonal_mul] at h
  have h' : (w j : k) = -(w i : k) := mul_left_cancel₀ hij (by
    calc
      M i j * (w j : k) = -((w i : k) * M i j) := h
      _ = M i j * -(w i : k) := by ring)
  have he : w j = -w i := Int.cast_injective (by simpa only [Int.cast_neg] using h')
  omega

private theorem inverse_mul_diagonal_of_cartanFlip
    (w : ι → ℤ) (W : Matˣ)
    (hW : W.val * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W.val) :
    W.inv * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W.inv := by
  let D := Matrix.diagonal fun i => (w i : k)
  have hMid : D * W.inv = W.inv * -D := by
    calc
      D * W.inv = (W.inv * W.val) * D * W.inv := by rw [W.inv_val, one_mul]
      _ = W.inv * (W.val * D) * W.inv := by rw [mul_assoc W.inv W.val]
      _ = W.inv * (-D * W.val) * W.inv := by rw [show W.val * D = -D * W.val from hW]
      _ = W.inv * -D := by
        rw [← mul_assoc W.inv (-D) W.val, mul_assoc (W.inv * -D), W.val_inv, mul_one]
  rw [mul_neg] at hMid
  change W.inv * D = -D * W.inv
  calc
    W.inv * D = -(D * W.inv) := by rw [hMid, neg_neg]
    _ = -D * W.inv := (neg_mul _ _).symm

set_option maxHeartbeats 1300000 in
/-- A matrix that flips the principal Cartan carries lower unitriangular
blocks to upper unitriangular blocks by inverse conjugation. -/
theorem blockUnitriangular_opposite_conjugate_of_cartanFlip
    (w : ι → ℤ) (W : Matˣ) (P : Mat)
    (hW : W.val * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W.val)
    (hP : BlockUnitriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) P) :
    BlockUnitriangular w (W.inv * P * W.val) := by
  classical
  have hInv := inverse_mul_diagonal_of_cartanFlip w W hW
  have hSplit : W.inv * P * W.val = 1 + W.inv * (P - 1) * W.val := by
    rw [mul_sub, sub_mul, mul_one, W.inv_val]
    abel
  apply (blockUnitriangular_iff_eq_one_on_nonstrict w _).mpr
  intro i j hij
  rw [hSplit, Matrix.add_apply, add_eq_left]
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : W.val t j = 0
  · rw [ht, mul_zero]
  have ht' := weight_sum_eq_zero_of_cartanFlip w W.val hW t j ht
  have hRow : (W.inv * (P - 1)) i t = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : W.inv i r = 0
    · rw [hr, zero_mul]
    have hr' := weight_sum_eq_zero_of_cartanFlip w W.inv hInv i r hr
    have hrt : ¬(OrderDual.toDual ∘ w : ι → ℤᵒᵈ) r < (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) t := by
      change ¬w t < w r
      omega
    have hDelta : (P - 1) r t = 0 := by
      rw [Matrix.sub_apply, (blockUnitriangular_iff_eq_one_on_nonstrict _ _).mp hP r t hrt, sub_self]
    rw [hDelta, mul_zero]
  rw [hRow, zero_mul]

set_option maxHeartbeats 1300000 in
/-- Conjugation by a Cartan flip carries an upper block-triangular matrix
into the opposite block-triangular matrices. -/
theorem blockTriangular_opposite_conjugate_of_cartanFlip
    (w : ι → ℤ) (W : Matˣ) (P : Mat)
    (hW : W.val * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W.val)
    (hP : P.BlockTriangular w) :
    (W.val * P * W.inv).BlockTriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) := by
  classical
  have hInv := inverse_mul_diagonal_of_cartanFlip w W hW
  intro i j hij
  change w i < w j at hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : W.inv t j = 0
  · rw [ht, mul_zero]
  have ht' := weight_sum_eq_zero_of_cartanFlip w W.inv hInv t j ht
  have hRow : (W.val * P) i t = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : W.val i r = 0
    · rw [hr, zero_mul]
    have hr' := weight_sum_eq_zero_of_cartanFlip w W.val hW i r hr
    have hrt : w t < w r := by omega
    rw [hP hrt, mul_zero]
  rw [hRow, zero_mul]

variable {H η : Type*} [CommRing H] [HopfAlgebra k H] [Fintype η] [DecidableEq η]

local notation "G" => (H →ₐ[k] k)

set_option maxHeartbeats 1500000 in
/-- The point matrix of a Cartan flip anticommutes with the principal
diagonal operator in the faithful representation. -/
theorem pointMatrix_mul_of_actualCartanFlip
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (n : G) (h : hopfInvariantDerivations k H) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val h = Matrix.diagonal (fun i => (w i : k)))
    (hAct : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n h = -h) :
    let W := (hopfPointMatrix (A := k) U hΔ hε n).val
    W * Matrix.diagonal (fun i => (w i : k)) = -Matrix.diagonal (fun i => (w i : k)) * W := by
  letI : Group G := hopfPointGroup
  let π := hopfPointMatrix (A := k) U hΔ hε
  let W := π n
  let D := hopfLieMatrix U.val h
  let J := hopfLieVectorInvariantDerivations (k := k) (H := H)
  have hConj : W.val * D * W.inv = -D := by
    calc
      _ = hopfLieMatrix U.val (hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n h) := by
        rw [hopfAdjointInvariantDerivationsLieEquiv_apply, hopfLieMatrix_invariantDerivations,
          hopfCotangentMatrix_adjoint U hΔ hε n, ← hopfLieMatrix_invariantDerivations, J.apply_symm_apply]
      _ = _ := by
        rw [hAct]
        exact LieHom.map_neg (hopfLieMatrixHom U.val hΔ) h
  have hW : W.val * D = -D * W.val := by
    calc
      W.val * D = (W.val * D * W.inv) * W.val := by rw [mul_assoc, W.inv_val, mul_one]
      _ = _ := by rw [hConj]
  simpa only [D, hDiag] using hW

/-- In the actual affine group, a Cartan flip conjugates every lower
block-unitriangular point into the actual upper block subgroup. -/
theorem blockUnitriangular_opposite_of_actualCartanFlip
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (n p : G) (h : hopfInvariantDerivations k H) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val h = Matrix.diagonal (fun i => (w i : k)))
    (hAct : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n h = -h)
    (hp : BlockUnitriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) (U.val.map p)) :
    letI : Group G := hopfPointGroup
    BlockUnitriangular w (U.val.map (n⁻¹ * p * n)) := by
  letI : Group G := hopfPointGroup
  let π := hopfPointMatrix (A := k) U hΔ hε
  let W := π n
  have hW' := pointMatrix_mul_of_actualCartanFlip c U hΔ hε hGen n h w hDiag hAct
  have hB := blockUnitriangular_opposite_conjugate_of_cartanFlip w W (U.val.map p) hW' hp
  change BlockUnitriangular w (π (n⁻¹ * p * n)).val
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  exact hB

/-- In the actual affine group, a Cartan flip takes the upper Borel into
the opposite Borel. -/
theorem blockTriangular_opposite_of_actualCartanFlip
    (c : Basis η k (HopfCotangent k H)) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (n p : G) (h : hopfInvariantDerivations k H) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val h = Matrix.diagonal (fun i => (w i : k)))
    (hAct : hopfAdjointInvariantDerivationsLieEquiv c U hΔ hε hGen n h = -h)
    (hp : (U.val.map p).BlockTriangular w) :
    letI : Group G := hopfPointGroup
    (U.val.map (n * p * n⁻¹)).BlockTriangular (OrderDual.toDual ∘ w : ι → ℤᵒᵈ) := by
  letI : Group G := hopfPointGroup
  let π := hopfPointMatrix (A := k) U hΔ hε
  let W := π n
  have hW' := pointMatrix_mul_of_actualCartanFlip c U hΔ hε hGen n h w hDiag hAct
  have hB := blockTriangular_opposite_conjugate_of_cartanFlip w W (U.val.map p) hW' hp
  change (π (n * p * n⁻¹)).val.BlockTriangular _
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  exact hB

end

end EValuesFactorization
