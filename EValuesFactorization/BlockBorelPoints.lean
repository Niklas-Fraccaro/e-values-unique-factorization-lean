import EValuesFactorization.ActualBlockGeneration
import Mathlib.LinearAlgebra.Matrix.Block

/-! The actual block Borel points are the product of the middle and upper subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

universe u

variable {k H : Type u} {ι β : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]
  (w : ι → β) (M : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)

local notation "G" => (H →ₐ[k] k)

/-- In the faithful matrix coordinates, the block upper triangular points
form a subgroup of the actual affine group. -/
def blockTriangularPoints : letI : Group G := hopfPointGroup; Subgroup G := by
  letI : Group G := hopfPointGroup
  let ρ := hopfPointMatrix (A := k) M hΔ hε
  refine
    { carrier := {p | (ρ p).val.BlockTriangular w}
      mul_mem' := ?_
      one_mem' := ?_
      inv_mem' := ?_ }
  · intro p q hp hq
    change (ρ (p * q)).val.BlockTriangular w
    rw [map_mul, Units.val_mul]
    exact Matrix.BlockTriangular.mul hp hq
  · change (ρ 1).val.BlockTriangular w
    rw [map_one, Units.val_one]
    exact Matrix.blockTriangular_one
  · intro p hp
    letI : Invertible (ρ p).val := (ρ p).isUnit.invertible
    change (ρ p⁻¹).val.BlockTriangular w
    rw [map_inv]
    change (ρ p).inv.BlockTriangular w
    rw [← Matrix.inv_eq_left_inv (ρ p).inv_val]
    exact Matrix.blockTriangular_inv_of_blockTriangular hp

section Factorization

variable {Q : Type u} {σ τ : Type*} [CharZero k] [IsAlgClosed k]
  [IsDomain H] [Algebra.FiniteType k H] [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype σ] [Fintype τ]

local notation "wL" => (OrderDual.toDual ∘ w : ι → βᵒᵈ)
local notation "IL" => blockUnitriangularIdeal wL M.val
local notation "IR" => blockUnitriangularIdeal w M.val

set_option maxHeartbeats 2100000 in
/-- The block Borel of the actual affine group lies in the leading-minor
open and factors through the actual middle and upper subgroups. -/
theorem exists_blockBorel_factorization
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] Q) (hπ : Surjective π)
    (hDiag : ∀ i j, w i ≠ w j → π (M.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix M.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix M.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (p : G) (hp : p ∈ blockTriangularPoints w M hΔ hε) :
    ∃ (d : Q →ₐ[k] k) (r : H ⧸ IR →ₐ[k] k),
      p = hopfPointMul (d.comp (π : H →ₐ[k] Q)) (r.comp (Ideal.Quotient.mkₐ k IR)) := by
  classical
  letI : Group G := hopfPointGroup
  let B := blockTriangularPoints w M hΔ hε
  let ρ := hopfPointMatrix (A := k) M hΔ hε
  have hpM : (M.val.map p).BlockTriangular w := hp
  letI : Invertible (M.val.map p) := (ρ p).isUnit.invertible
  have hpOpen : p (blockLeadingDetProduct w M.val) ≠ 0 := by
    change p.toRingHom (blockLeadingDetProduct w M.val) ≠ 0
    rw [blockLeadingDetProduct_map, blockLeadingDetProduct]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    letI := hpM.invertibleToBlock (w i)
    exact (Matrix.isUnit_det_of_invertible _).ne_zero
  obtain ⟨l, d, r, h⟩ := exists_tripleFactorization_at_actualBigCell w M hΔ hε hGen π hπ hDiag
    xL xR hxL hxR hSpan p hpOpen
  let L := l.comp (Ideal.Quotient.mkₐ k IL)
  let D := d.comp (π : H →ₐ[k] Q)
  let R := r.comp (Ideal.Quotient.mkₐ k IR)
  have hD : D ∈ B := by
    change (M.val.map D).BlockTriangular w
    intro i j hij
    change d (π (M.val i j)) = 0
    rw [hDiag i j (ne_of_gt hij), map_zero]
  have hR : R ∈ B :=
    ((blockUnitriangular_quotientMatrix (k := k) w M).map r.toRingHom).1
  have hProd : p = L * (D * R) := h
  have hL : L ∈ B := by
    have he : p * (D * R)⁻¹ = L := by rw [hProd, mul_inv_cancel_right]
    exact he ▸ B.mul_mem hp (B.inv_mem (B.mul_mem hD hR))
  have hLupper : (M.val.map L).BlockTriangular w := hL
  have hLlower : BlockUnitriangular wL (M.val.map L) :=
    (blockUnitriangular_quotientMatrix (k := k) (β := βᵒᵈ) wL M).map l.toRingHom
  have hI : M.val.map L = 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : w j < w i
    · rw [hLupper hij, Matrix.one_apply_ne (fun he => hij.ne (congrArg w he.symm))]
    · exact (blockUnitriangular_iff_eq_one_on_nonstrict wL _).mp hLlower i j hij
  have hLone : L = 1 := by
    apply AlgHom.ext_of_adjoin_eq_top hGen
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change L (M.val i j) = Coalgebra.counit (R := k) (M.val i j)
    rw [hε, ← Matrix.one_apply]
    exact congrArg (fun X : Matrix ι ι k => X i j) hI
  refine ⟨d, r, ?_⟩
  change p = D * R
  rw [hProd, hLone, one_mul]

end Factorization

end

end EValuesFactorization
