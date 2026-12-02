import EValuesFactorization.QuantitativeDerivativeLattice
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A bounded derivative-stable lattice gives a quantitative matrix gauge. -/

noncomputable section

open scoped Matrix

namespace EValuesFactorization

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype ι] [DecidableEq ι]

local notation "R" => normUnitBall K

/-- A basis of a bounded coordinate lattice gives an invertible field matrix.
Its inverse sends every element of the lattice to an integral column. -/
theorem exists_matrixUnit_of_bounded_vectorNormLattice [IsDiscreteValuationRing R]
    (L : Submodule R (ι → K)) (hL : vectorNormUnitBall K ι ≤ L)
    {B : ℝ} (hBound : ∀ x ∈ L, ‖x‖ ≤ B) :
    ∃ X : (Matrix ι ι K)ˣ,
      (∀ j, (fun i => (X : Matrix ι ι K) i j) ∈ L) ∧
      (∀ i j, ‖(X : Matrix ι ι K) i j‖ ≤ B) ∧
      (∀ i j, ‖(↑X⁻¹ : Matrix ι ι K) i j‖ ≤ 1) ∧
      (∀ x ∈ L, ∀ i, ‖((↑X⁻¹ : Matrix ι ι K) *ᵥ x) i‖ ≤ 1) := by
  obtain ⟨b⟩ := exists_basis_of_bounded_vectorNormLattice L hL hBound
  let e (j : ι) : L := ⟨fun i => (1 : Matrix ι ι K) i j, hL (by
    change ‖fun i => (1 : Matrix ι ι K) i j‖ ≤ 1
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases h : i = j <;> simp [Matrix.one_apply, h])⟩
  let V : Matrix ι ι K := fun i j => (b j).val i
  let W : Matrix ι ι K := fun i j => b.repr (e j) i
  have hRepr (x : L) : V *ᵥ (fun j => (b.repr x j : K)) = x.val := by
    funext i
    let f : L →ₗ[R] K := (LinearMap.proj i).comp L.subtype
    have h := congrArg f (b.sum_repr x)
    rw [map_sum] at h
    change (∑ j, (b.repr x j : K) * (b j).val i) = x.val i at h
    simpa only [Matrix.mulVec, dotProduct, V, mul_comm] using h
  have hInv : V * W = 1 := by
    ext i j : 1
    have h := congrFun (hRepr (e j)) i
    change (∑ k, V i k * W k j) = (1 : Matrix ι ι K) i j at h
    simpa only [Matrix.mul_apply] using h
  have hDet : V.det * W.det = 1 := by rw [← Matrix.det_mul, hInv, Matrix.det_one]
  obtain ⟨X, hX⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_of_mul_eq_one _ _ hDet)
  have hXW : (↑X⁻¹ : Matrix ι ι K) = W := calc
    _ = (↑X⁻¹ : Matrix ι ι K) * (V * W) := by rw [hInv, mul_one]
    _ = W := by rw [← mul_assoc, ← hX, X.inv_mul, one_mul]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hX]
    exact (b j).property
  · intro i j
    rw [hX]
    exact (norm_le_pi_norm (b j).val i).trans (hBound _ (b j).property)
  · intro i j
    rw [hXW]
    exact (b.repr (e j) i).property
  · intro x hx i
    let u : L := ⟨x, hx⟩
    have hu : V *ᵥ (fun j => (b.repr u j : K)) = x := hRepr u
    have hProd : (↑X⁻¹ : Matrix ι ι K) *ᵥ x = (fun j => (b.repr u j : K)) := by
      rw [← hu, Matrix.mulVec_mulVec, ← hX, X.inv_mul, Matrix.one_mulVec]
    rw [hProd]
    exact (b.repr u i).property

/-- A differential connection with uniformly bounded powers has a gauge over
the discretely normed field with integral transformed connection, integral
inverse gauge, and the rank-minus-one norm cost. -/
theorem exists_normAdaptedGauge_of_bounded_powers [IsDiscreteValuationRing R] [Nonempty ι]
    (δ : K → K) (D : (ι → K) →+ (ι → K))
    (hδ : ∀ a, ‖δ a‖ ≤ ‖a‖) (hD : ∀ (a : K) x, D (a • x) = a • D x + δ a • x)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (hGrowth : ∀ x, ‖D x‖ ≤ C * ‖x‖)
    (hBound : ∀ n x, ‖x‖ ≤ 1 → ‖(D : (ι → K) → (ι → K))^[n] x‖ ≤ B) :
    ∃ X : (Matrix ι ι K)ˣ,
      (∀ i j, ‖(X : Matrix ι ι K) i j‖ ≤ C ^ (Fintype.card ι - 1)) ∧
      (∀ i j, ‖(↑X⁻¹ : Matrix ι ι K) i j‖ ≤ 1) ∧
      (∀ i j, ‖((↑X⁻¹ : Matrix ι ι K) *ᵥ D (fun k => (X : Matrix ι ι K) k j)) i‖ ≤ 1) := by
  let S := vectorNormUnitBall K ι
  let L := derivativeStableSpan D S
  obtain ⟨X, hX, hXNorm, hXInv, hCoord⟩ := exists_matrixUnit_of_bounded_vectorNormLattice L
    (le_derivativeStableSpan D S)
    (fun _ hx => norm_le_of_mem_stable_vectorNormUnitBall δ D hδ hD hB hC hGrowth hBound hx)
  exact ⟨X, hXNorm, hXInv, fun i j => hCoord _ (derivativeStableSpan_apply_mem D S (hX j)) i⟩

end EValuesFactorization
