import EValuesFactorization.BigCellGeneration
import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.BlockUnitriangularLie
import EValuesFactorization.PointwiseLDUChart

/-! The two closed unipotent subgroups and the middle subgroup generate the group of points. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct Matrix

universe u

variable {k H Q : Type u} {ι β σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]
  (w : ι → β) (M : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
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

local notation "wL" => (OrderDual.toDual ∘ w : ι → βᵒᵈ)
local notation "IL" => blockUnitriangularIdeal wL M.val
local notation "IR" => blockUnitriangularIdeal w M.val
local notation "LQ" => H ⧸ IL
local notation "RQ" => H ⧸ IR

set_option maxHeartbeats 1300000 in
include hΔ hε hGen hπ hDiag hxL hxR hSpan in
/-- Every point of the actual leading-minor open is a product of an actual
closed lower subgroup point, a middle subgroup point and an upper subgroup point. -/
theorem exists_tripleFactorization_at_actualBigCell
    (p : H →ₐ[k] k) (hp : p (blockLeadingDetProduct w M.val) ≠ 0) :
    ∃ (l : LQ →ₐ[k] k) (d : Q →ₐ[k] k) (r : RQ →ₐ[k] k),
      p = hopfPointMul (l.comp (Ideal.Quotient.mkₐ k IL)) (hopfPointMul
        (d.comp (π : H →ₐ[k] Q)) (r.comp (Ideal.Quotient.mkₐ k IR))) := by
  classical
  let hL := blockUnitriangularIdeal_isHopf wL M hΔ hε
  let hR := blockUnitriangularIdeal_isHopf w M hΔ hε
  letI : HopfAlgebra k LQ := hL.quotientHopf
  letI : HopfAlgebra k RQ := hR.quotientHopf
  let πL : H →ₐc[k] LQ := hL.quotientBialgHom
  let πR : H →ₐc[k] RQ := hR.quotientBialgHom
  obtain ⟨eL, heL⟩ := exists_equivFin_of_weights wL
  obtain ⟨eR, heR⟩ := exists_equivFin_of_weights w
  obtain ⟨_, ⟨cL⟩⟩ := blockUnitriangularQuotient_polynomial wL M hΔ hε hGen eL heL
  obtain ⟨_, ⟨cR⟩⟩ := blockUnitriangularQuotient_polynomial w M hΔ hε hGen eR heR
  letI : IsDomain LQ := Equiv.isDomain cL.symm.toRingEquiv
  letI : IsDomain RQ := Equiv.isDomain cR.symm.toRingEquiv
  letI : IsDomain (LQ ⊗[k] Q) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain ((LQ ⊗[k] Q) ⊗[k] RQ) := tensorProduct_isDomain_of_isAlgClosed
  choose yL hyL using fun r => exists_blockUnitriangularLieLift wL M hΔ hε (xL r) (hxL r)
  choose yR hyR using fun r => exists_blockUnitriangularLieLift w M hΔ hε (xR r) (hxR r)
  refine exists_tripleFactorization_at_leadingMinor w M hΔ hε hGen πL π πR
    Ideal.Quotient.mk_surjective hπ Ideal.Quotient.mk_surjective
    (blockUnitriangular_quotientMatrix (k := k) (β := βᵒᵈ) wL M) hDiag
    (blockUnitriangular_quotientMatrix (k := k) w M) ?_ p hp
  intro t
  obtain ⟨⟨z, l, r⟩, h⟩ := hSpan t
  refine ⟨∑ i, l i • yL i, z, ∑ i, r i • yR i, ?_⟩
  simpa only [map_sum, map_smul, πL, πR, hyL, hyR] using h

set_option maxHeartbeats 900000 in
include hΔ hε hGen hπ hDiag hxL hxR hSpan in
/-- The actual closed lower, middle and upper subgroups generate all points
of the affine group. -/
theorem subgroup_eq_top_of_actualBlockFactors :
    letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
    ∀ S : Subgroup (H →ₐ[k] k),
      (∀ l : LQ →ₐ[k] k, l.comp (Ideal.Quotient.mkₐ k IL) ∈ S) →
      (∀ d : Q →ₐ[k] k, d.comp (π : H →ₐ[k] Q) ∈ S) →
      (∀ r : RQ →ₐ[k] k, r.comp (Ideal.Quotient.mkₐ k IR) ∈ S) →
      S = ⊤ := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup (k := k) (H := H) (A := k)
  change ∀ S : Subgroup (H →ₐ[k] k), _ → _ → _ → S = ⊤
  intro S hSL hSD hSR
  let a := blockLeadingDetProduct w M.val
  let ε := Bialgebra.counitAlgHom k H
  have hεa : ε a = 1 := by
    change ε.toRingHom (blockLeadingDetProduct w M.val) = 1
    rw [blockLeadingDetProduct_map w ε.toRingHom]
    have hM : M.val.map ε.toRingHom = 1 := Matrix.ext fun i j => (hε i j).trans Matrix.one_apply.symm
    rw [hM, blockLeadingDetProduct]
    simp only [Matrix.toBlock_one_self, Matrix.det_one, Finset.prod_const_one]
  have ha : a ≠ 0 := by
    intro h
    exact zero_ne_one ((map_zero ε).symm.trans (h ▸ hεa))
  have hOpen (p : H →ₐ[k] k) (hp : p a ≠ 0) : p ∈ S := by
    obtain ⟨l, d, r, h⟩ := exists_tripleFactorization_at_actualBigCell w M hΔ hε hGen π hπ hDiag
      xL xR hxL hxR hSpan p hp
    rw [h]
    exact S.mul_mem (hSL l) (S.mul_mem (hSD d) (hSR r))
  apply top_unique
  intro q _
  obtain ⟨p, r, hp, hr, hq⟩ := exists_mul_inv_of_principalOpen ha q
  rw [hq]
  exact S.mul_mem (hOpen p hp) (S.inv_mem (hOpen r hr))

end

end EValuesFactorization
