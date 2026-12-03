import EValuesFactorization.HopfMapFromPoints
import WideE.HopfSubalgebra

/-! A pointwise matrix representation gives its literal affine Hopf image. -/

noncomputable section

open WideE
open scoped BigOperators Matrix TensorProduct

namespace EValuesFactorization

variable {k H ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι]

/-- The coordinate image of a matrix representation, with its inverse
coordinates included as generators. -/
def matrixHopfCoordinateImage (U : Matrix ι ι H) : Subalgebra k H :=
  Algebra.adjoin k
    (Set.range (fun ij : ι × ι => U ij.1 ij.2) ∪
      Set.range (fun ij : ι × ι => hopfAntipodeAlgHom k H (U ij.1 ij.2)))

set_option maxHeartbeats 1300000 in
/-- Multiplication on scalar points determines the matrix comultiplication
identity over the original coordinate algebra. -/
theorem matrix_comul_of_pointwise_multiplicative (U : Matrix ι ι H)
    (hSep : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    (hMul : ∀ p q : H →ₐ[k] k, U.map (hopfPointMul p q) = U.map p * U.map q)
    (i j : ι) :
    Bialgebra.comulAlgHom k H (U i j) = ∑ l, U i l ⊗ₜ[k] U l j := by
  by_contra h
  obtain ⟨p, q, hpq⟩ := tensorPoint_separates_of_separates hSep _ (sub_ne_zero.mpr h)
  apply hpq
  rw [map_sub]
  apply sub_eq_zero.mpr
  have hEntry := congrArg (fun M : Matrix ι ι k => M i j) (hMul p q)
  change tensorPoint p q (Bialgebra.comulAlgHom k H (U i j)) = ∑ l, p (U i l) * q (U l j) at hEntry
  simpa only [map_sum, tensorPoint_tmul] using hEntry

set_option maxHeartbeats 1500000 in
/-- Once the actual scalar matrix family is multiplicative, its coordinate
image is a Hopf subalgebra with its original inclusion. -/
theorem matrixHopfCoordinateImage_isHopf (U : Matrix ι ι H)
    (hSep : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    (hMul : ∀ p q : H →ₐ[k] k, U.map (hopfPointMul p q) = U.map p * U.map q) :
    IsHopfSubalgebra (matrixHopfCoordinateImage (k := k) U) := by
  let D := matrixHopfCoordinateImage (k := k) U
  let S := hopfAntipodeAlgHom k H
  let Δ := Bialgebra.comulAlgHom k H
  let e := Algebra.TensorProduct.map D.val D.val
  have hU (i j : ι) : U i j ∈ D := Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hS (i j : ι) : S (U i j) ∈ D := Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)
  have hΔ (i j : ι) : Δ (U i j) = ∑ l, U i l ⊗ₜ[k] U l j :=
    matrix_comul_of_pointwise_multiplicative U hSep hMul i j
  have hΔS (i j : ι) : Δ (S (U i j)) = ∑ l, S (U l j) ⊗ₜ[k] S (U i l) := by
    have h := AlgHom.congr_fun (hopfComulAlgHom_comp_antipode (k := k) (H := H)) (U i j)
    change Δ (S (U i j)) = Algebra.TensorProduct.comm k H H
      (Algebra.TensorProduct.map S S (Δ (U i j))) at h
    rw [h, hΔ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
  have hComul : D ≤ e.range.comap Δ := by
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · change Δ (U i j) ∈ e.range
      refine ⟨∑ l, (⟨U i l, hU i l⟩ : D) ⊗ₜ[k] (⟨U l j, hU l j⟩ : D), ?_⟩
      rw [hΔ, map_sum]
      exact Finset.sum_congr rfl fun _ _ => Algebra.TensorProduct.map_tmul _ _ _ _
    · change Δ (S (U i j)) ∈ e.range
      refine ⟨∑ l, (⟨S (U l j), hS l j⟩ : D) ⊗ₜ[k] (⟨S (U i l), hS i l⟩ : D), ?_⟩
      rw [hΔS, map_sum]
      exact Finset.sum_congr rfl fun _ _ => Algebra.TensorProduct.map_tmul _ _ _ _
  have hAntipode : D ≤ D.comap S := by
    apply Algebra.adjoin_le
    rintro a (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact hS i j
    · change S (S (U i j)) ∈ D
      have h := AlgHom.congr_fun (hopfAntipodeAlgHom_comp_self (k := k) (H := H)) (U i j)
      change S (S (U i j)) = U i j at h
      exact h.symm ▸ hU i j
  exact ⟨fun x => hComul x.property, fun x => hAntipode x.property⟩

end EValuesFactorization
