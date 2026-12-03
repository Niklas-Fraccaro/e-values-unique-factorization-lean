import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.BlockUnitriangularLie
import EValuesFactorization.DominantLDUChart
import EValuesFactorization.TripleHopfProduct
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The leading minor chart obtained from a torus and the actual unipotent subgroups. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

section TensorGenerators

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private theorem tensorSubalgebra_eq_top (S : Subalgebra k (A ⊗[k] B))
    (hA : ∀ a : A, (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) a ∈ S)
    (hB : ∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) b ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul a b =>
    have h := S.mul_mem (hA a) (hB b)
    change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) ∈ S at h
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

variable {H ι : Type*} [CommRing H] [Algebra k H] (M : Matrix ι ι H)

private theorem all_mem_of_generating_quotient
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M ij.1 ij.2) = ⊤)
    (π : H →ₐ[k] A) (hπ : Surjective π) (f : A →ₐ[k] B) (S : Subalgebra k B)
    (h : ∀ i j, f (π (M i j)) ∈ S) : ∀ a, f a ∈ S := by
  intro a
  obtain ⟨b, rfl⟩ := hπ a
  change b ∈ (S.comap f).comap π
  have hLe : Algebra.adjoin k (Set.range fun ij : ι × ι => M ij.1 ij.2) ≤ (S.comap f).comap π := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h i j
  rw [hGen] at hLe
  exact hLe (by simp)

end TensorGenerators

universe u

variable {k H Q : Type u} {ι β σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]
  (w : ι → β) (M : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (M.val i j) = ∑ l, M.val i l ⊗ₜ[k] M.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (M.val i j) = if i = j then 1 else 0)
  (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => M.val ij.1 ij.2) = ⊤)

local notation "wL" => (OrderDual.toDual ∘ w : ι → βᵒᵈ)
local notation "IL" => blockUnitriangularIdeal wL M.val
local notation "IR" => blockUnitriangularIdeal w M.val
local notation "LQ" => H ⧸ IL
local notation "RQ" => H ⧸ IR
local notation "T" => (LQ ⊗[k] Q) ⊗[k] RQ
local notation "g" => HopfLieVector k H k

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 150000 in
include hΔ hε hGen in
/-- The leading-minor localization is the product of the closed lower and upper
block unitriangular subgroups and the middle subgroup when these tangents span. -/
theorem exists_actualBlockBigCell
    (π : H →ₐc[k] Q) (hπ : Surjective π)
    (hDiag : ∀ i j, w i ≠ w j → π (M.val i j) = 0)
    (xL : σ → g) (xR : τ → g)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix M.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix M.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r) :
    ∃ (dL dR : ℕ),
      Nonempty (Localization.Away (blockLeadingDetProduct w M.val) ≃ₐ[k]
        MvPolynomial (Fin dR) (MvPolynomial (Fin dL) Q)) := by
  classical
  have hLeft : IsHopfIdeal k IL :=
    blockUnitriangularIdeal_isHopf (β := βᵒᵈ) (OrderDual.toDual ∘ w) M hΔ hε
  have hRight : IsHopfIdeal k IR := blockUnitriangularIdeal_isHopf w M hΔ hε
  letI : HopfAlgebra k LQ := hLeft.quotientHopf
  letI : HopfAlgebra k RQ := hRight.quotientHopf
  let πL : H →ₐc[k] LQ := hLeft.quotientBialgHom
  let πR : H →ₐc[k] RQ := hRight.quotientBialgHom
  obtain ⟨eL, heL⟩ := exists_equivFin_of_weights wL
  obtain ⟨eR, heR⟩ := exists_equivFin_of_weights w
  obtain ⟨dL, ⟨cL⟩⟩ := blockUnitriangularQuotient_polynomial wL M hΔ hε hGen eL heL
  obtain ⟨dR, ⟨cR⟩⟩ := blockUnitriangularQuotient_polynomial w M hΔ hε hGen eR heR
  let cMid : LQ ⊗[k] Q ≃ₐ[k] MvPolynomial (Fin dL) Q :=
    ((Algebra.TensorProduct.comm k LQ Q).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : Q ≃ₐ[k] Q) cL.symm)).trans
      ((MvPolynomial.algebraTensorAlgEquiv k Q).restrictScalars k)
  let c : T ≃ₐ[k] MvPolynomial (Fin dR) (MvPolynomial (Fin dL) Q) :=
    (Algebra.TensorProduct.congr cMid cR.symm).trans
      ((MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial (Fin dL) Q)).restrictScalars k)
  letI : IsDomain T := Equiv.isDomain c.toRingEquiv
  choose yL hyL using fun r => exists_blockUnitriangularLieLift wL M hΔ hε (xL r) (hxL r)
  choose yR hyR using fun r => exists_blockUnitriangularLieLift w M hΔ hε (xR r) (hxR r)
  let f := tripleHopfProduct πL π πR
  have hf : Injective f := by
    apply tripleHopfProduct_injective
    intro t
    obtain ⟨⟨z, l, r⟩, h⟩ := hSpan t
    refine ⟨∑ i, l i • yL i, z, ∑ i, r i • yR i, ?_⟩
    simpa only [map_sum, map_smul, πL, πR, hyL, hyR] using h
  let jL : LQ →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let jQ : Q →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let jR : RQ →ₐ[k] T := Algebra.TensorProduct.includeRight
  let pL := jL.comp (πL : H →ₐ[k] LQ)
  let pQ := jQ.comp (π : H →ₐ[k] Q)
  let pR := jR.comp (πR : H →ₐ[k] RQ)
  letI : Group (H →ₐ[k] T) := hopfPointGroup (k := k) (H := H) (A := T)
  let ρ := hopfPointMatrix (A := T) M hΔ hε
  let L := ρ pL
  let D := ρ pQ
  let U := ρ pR
  have hM : M.val.map f = L.val * D.val * U.val := by
    change (ρ (pL * (pQ * (pR * 1)))).val = _
    rw [mul_one, map_mul, map_mul]
    exact congrArg Units.val (mul_assoc L D U).symm
  have hL : BlockUnitriangular wL L.val := by
    change BlockUnitriangular wL ((M.val.map (Ideal.Quotient.mkₐ k IL)).map jL.toRingHom)
    exact BlockUnitriangular.map (R := LQ) (S := T) (β := βᵒᵈ)
      (blockUnitriangular_quotientMatrix (k := k) (β := βᵒᵈ) wL M) jL.toRingHom
  have hU : BlockUnitriangular w U.val := by
    change BlockUnitriangular w ((M.val.map (Ideal.Quotient.mkₐ k IR)).map jR.toRingHom)
    exact BlockUnitriangular.map (R := RQ) (S := T)
      (blockUnitriangular_quotientMatrix (k := k) w M) jR.toRingHom
  have hD (i j : ι) (h : w i ≠ w j) : D.val i j = 0 := by
    change jQ (π (M.val i j)) = 0
    rw [hDiag i j h, map_zero]
  have hTop (S : Subalgebra k T) (hSL : ∀ i j, L.val i j ∈ S)
      (hSD : ∀ i j, D.val i j ∈ S) (_ : ∀ i j, D.val⁻¹ i j ∈ S)
      (hSU : ∀ i j, U.val i j ∈ S) : S = ⊤ := by
    have mL : ∀ a : LQ, jL a ∈ S :=
      all_mem_of_generating_quotient (k := k) (A := LQ) (B := T) M.val hGen (πL : H →ₐ[k] LQ)
        Ideal.Quotient.mk_surjective jL S hSL
    have mQ : ∀ a : Q, jQ a ∈ S :=
      all_mem_of_generating_quotient (k := k) (A := Q) (B := T) M.val hGen (π : H →ₐ[k] Q)
        hπ jQ S hSD
    have mR : ∀ a : RQ, jR a ∈ S :=
      all_mem_of_generating_quotient (k := k) (A := RQ) (B := T) M.val hGen (πR : H →ₐ[k] RQ)
        Ideal.Quotient.mk_surjective jR S hSU
    let j : LQ ⊗[k] Q →ₐ[k] T := Algebra.TensorProduct.includeLeft
    have hj : S.comap j = ⊤ := tensorSubalgebra_eq_top (S.comap j) mL mQ
    refine tensorSubalgebra_eq_top S (fun a => ?_) mR
    change a ∈ S.comap j
    simp [hj]
  exact ⟨dL, dR, ⟨(dominantLDUChart w f hf M L D U hM hL.1 hL.2 hD hU.1 hU.2 hTop).trans c⟩⟩

end

end EValuesFactorization
