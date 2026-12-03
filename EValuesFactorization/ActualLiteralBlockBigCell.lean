import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.BlockUnitriangularLie
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.PointwiseLDUChart

/-! The leading minor chart keeps the actual multiplication map of the
two strict block subgroups and the intervening diagonal torus. -/

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

universe u

variable {k H Q : Type u} {ι β σ τ : Type*}
  [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]

set_option maxHeartbeats 2750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The literal multiplication chart of the strict block quotients has the
principal leading-minor localization as its source. -/
theorem exists_actualLiteralBlockBigCell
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
        ∑ r, z.2.2 r • xR r) :
    let wL := (OrderDual.toDual ∘ w : ι → βᵒᵈ)
    let IL := blockUnitriangularIdeal wL M.val
    let IR := blockUnitriangularIdeal w M.val
    let hL := blockUnitriangularIdeal_isHopf wL M hΔ hε
    let hR := blockUnitriangularIdeal_isHopf w M hΔ hε
    let L := H ⧸ IL
    let R := H ⧸ IR
    letI : HopfAlgebra k L := hL.quotientHopf
    letI : HopfAlgebra k R := hR.quotientHopf
    let πL : H →ₐc[k] L := hL.quotientBialgHom
    let πR : H →ₐc[k] R := hR.quotientBialgHom
    let f := blockLeadingDetProduct w M.val
    ∃ (l r : ℕ) (chart : Localization.Away f ≃ₐ[k] ((L ⊗[k] Q) ⊗[k] R)),
      Nonempty (MvPolynomial (Fin l) k ≃ₐ[k] L) ∧ Nonempty (MvPolynomial (Fin r) k ≃ₐ[k] R) ∧
      ∀ a : H, chart (algebraMap H (Localization.Away f) a) = tripleHopfProduct πL π πR a := by
  intro wL IL IR hL hR L R
  letI : HopfAlgebra k L := hL.quotientHopf
  letI : HopfAlgebra k R := hR.quotientHopf
  intro πL πR f
  obtain ⟨eL, heL⟩ := exists_equivFin_of_weights wL
  obtain ⟨eR, heR⟩ := exists_equivFin_of_weights w
  obtain ⟨l, ⟨cL⟩⟩ := blockUnitriangularQuotient_polynomial wL M hΔ hε hGen eL heL
  obtain ⟨r, ⟨cR⟩⟩ := blockUnitriangularQuotient_polynomial w M hΔ hε hGen eR heR
  letI : IsDomain L := MulEquiv.isDomain _ cL.symm.toMulEquiv
  letI : IsDomain R := MulEquiv.isDomain _ cR.symm.toMulEquiv
  letI : IsDomain (L ⊗[k] Q) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain ((L ⊗[k] Q) ⊗[k] R) := tensorProduct_isDomain_of_isAlgClosed
  choose yL hyL using fun r => exists_blockUnitriangularLieLift wL M hΔ hε (xL r) (hxL r)
  choose yR hyR using fun r => exists_blockUnitriangularLieLift w M hΔ hε (xR r) (hxR r)
  have hYL (i : σ) : hopfLiePullback (πL : H →ₐ[k] L) (BialgHomClass.counitAlgHom_comp πL) (yL i) = xL i :=
    hyL i
  have hYR (i : τ) : hopfLiePullback (πR : H →ₐ[k] R) (BialgHomClass.counitAlgHom_comp πR) (yR i) = xR i :=
    hyR i
  have hSum (a : HopfLieVector k H k) :
      ∃ (l : HopfLieVector k L k) (m : HopfLieVector k Q k) (r : HopfLieVector k R k),
        hopfLiePullback (πL : H →ₐ[k] L) (BialgHomClass.counitAlgHom_comp πL) l +
          hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) m +
          hopfLiePullback (πR : H →ₐ[k] R) (BialgHomClass.counitAlgHom_comp πR) r = a := by
    obtain ⟨⟨z, l, r⟩, h⟩ := hSpan a
    refine ⟨∑ i, l i • yL i, z, ∑ i, r i • yR i, ?_⟩
    simpa only [map_sum, map_smul, hYL, hYR] using h
  obtain ⟨chart, hChart⟩ := exists_tripleHopfMulChart w M hΔ hε hGen πL π πR
    (Ideal.Quotient.mkₐ_surjective k IL) hπ (Ideal.Quotient.mkₐ_surjective k IR)
    (blockUnitriangular_quotientMatrix (k := k) wL M) hDiag
    (blockUnitriangular_quotientMatrix (k := k) w M) hSum
  exact ⟨l, r, chart, ⟨cL⟩, ⟨cR⟩, hChart⟩

/-- The principal leading-minor denominator takes value one at the identity
of the faithful matrix representation. -/
theorem counit_blockLeadingDetProduct (w : ι → β) (M : Matrix ι ι H)
    (hε : ∀ i j, Bialgebra.counitAlgHom k H (M i j) = if i = j then 1 else 0) :
    Bialgebra.counitAlgHom k H (blockLeadingDetProduct w M) = 1 := by
  let e := Bialgebra.counitAlgHom k H
  have hM : M.map e.toRingHom = 1 := Matrix.ext fun i j => (hε i j).trans (Matrix.one_apply (i := i) (j := j)).symm
  change e.toRingHom (blockLeadingDetProduct w M) = 1
  rw [blockLeadingDetProduct_map, hM, blockLeadingDetProduct]
  simp

end EValuesFactorization
