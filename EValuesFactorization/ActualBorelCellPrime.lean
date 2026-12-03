import EValuesFactorization.BlockBorelPoints
import EValuesFactorization.BruhatLeadingMinors
import EValuesFactorization.OrbitProductPrime

/-! Closures of the opposite double cosets of the actual block Borels have prime ideals. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

universe u

variable {k H Q : Type u} {ι β σ τ : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing Q] [HopfAlgebra k Q] [IsDomain Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β] [Fintype σ] [Fintype τ]

local notation "G" => (H →ₐ[k] k)

omit [CharZero k] [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] [HopfAlgebra k Q] [IsDomain Q] in
private def blockBorelParameter (w : ι → β) (M : Matrix ι ι H) (π : H →ₐ[k] Q) :
    H →ₐ[k] (Q ⊗[k] (H ⧸ blockUnitriangularIdeal w M)) :=
  hopfPointMul (Algebra.TensorProduct.includeLeft.comp π)
    (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w M)))

set_option maxHeartbeats 1500000 in
private theorem mem_blockBorel_iff_exists_parameter
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hBlock : ∀ i j, w i ≠ w j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (p : G) :
    p ∈ blockTriangularPoints (k := k) w U hΔ hε ↔
      ∃ q : (Q ⊗[k] (H ⧸ blockUnitriangularIdeal w U.val)) →ₐ[k] k,
        q.comp (blockBorelParameter w U.val (π : H →ₐ[k] Q)) = p := by
  letI : Group G := hopfPointGroup
  let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
  let I := blockUnitriangularIdeal w U.val
  let R := H ⧸ I
  let A := Q ⊗[k] R
  let qR := Ideal.Quotient.mkₐ k I
  let f := blockBorelParameter w U.val (π : H →ₐ[k] Q)
  let L : Q →ₐ[k] A := Algebra.TensorProduct.includeLeft
  let T : R →ₐ[k] A := Algebra.TensorProduct.includeRight
  have hEval (q : A →ₐ[k] k) :
      q.comp f = hopfPointMul ((q.comp L).comp (π : H →ₐ[k] Q)) ((q.comp T).comp qR) := by
    change q.comp (hopfPointMul (L.comp (π : H →ₐ[k] Q)) (T.comp qR)) = _
    rw [hopfPointMul_postcompose, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  constructor
  · intro hp
    obtain ⟨d, r, h⟩ := exists_blockBorel_factorization w U hΔ hε hGen π hπ hBlock
      xL xR hxL hxR hSpan p hp
    let q := tensorPoint d r
    have hL : q.comp L = d := by
      apply AlgHom.ext
      intro a
      change tensorPoint d r (a ⊗ₜ[k] (1 : R)) = _
      rw [tensorPoint_tmul, map_one, mul_one]
    have hR : q.comp T = r := by
      apply AlgHom.ext
      intro a
      change tensorPoint d r ((1 : Q) ⊗ₜ[k] a) = _
      rw [tensorPoint_tmul, map_one, one_mul]
    refine ⟨q, ?_⟩
    rw [hEval, hL, hR]
    exact h.symm
  · rintro ⟨q, rfl⟩
    change q.comp f ∈ B
    rw [hEval]
    have hd : (q.comp L).comp (π : H →ₐ[k] Q) ∈ B := by
      change (U.val.map ((q.comp L).comp (π : H →ₐ[k] Q))).BlockTriangular w
      intro i j hij
      change (q.comp L) (π (U.val i j)) = 0
      rw [hBlock i j (ne_of_gt hij), map_zero]
    have hr : (q.comp T).comp qR ∈ B :=
      ((blockUnitriangular_quotientMatrix (k := k) w U).map (q.comp T).toRingHom).1
    exact B.mul_mem hd hr

set_option maxHeartbeats 2300000 in
/-- The ideal cutting out the closure of an actual opposite Borel cell is
prime, as both Borel point sets have integral affine parameter spaces. -/
theorem exists_prime_vanishingIdeal_of_actualOppositeCell
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] Q) (hπ : Surjective π) (hBlock : ∀ i j, w i ≠ w j → π (U.val i j) = 0)
    (xL : σ → HopfLieVector k H k) (xR : τ → HopfLieVector k H k)
    (hxL : ∀ r i j, ¬w j < w i → hopfCotangentMatrix U.val (xL r) i j = 0)
    (hxR : ∀ r i j, ¬w i < w j → hopfCotangentMatrix U.val (xR r) i j = 0)
    (hSpan : Surjective fun z : (HopfLieVector k Q k) × (σ → k) × (τ → k) =>
      (∑ r, z.2.1 r • xL r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xR r)
    (n : G) :
    letI : Group G := hopfPointGroup
    let B : Subgroup G := blockTriangularPoints (k := k) w U hΔ hε
    let B' : Subgroup G := blockTriangularPoints (k := k) (OrderDual.toDual ∘ w : ι → βᵒᵈ) U hΔ hε
    ∃ P : Ideal H, P.IsPrime ∧ ∀ x : H, x ∈ P ↔ ∀ l ∈ B', ∀ r ∈ B, (l * n * r) x = 0 := by
  classical
  letI : Group G := hopfPointGroup
  let wL : ι → βᵒᵈ := OrderDual.toDual ∘ w
  let LQ := H ⧸ blockUnitriangularIdeal wL U.val
  let RQ := H ⧸ blockUnitriangularIdeal w U.val
  obtain ⟨eL, heL⟩ := exists_equivFin_of_weights wL
  obtain ⟨eR, heR⟩ := exists_equivFin_of_weights w
  obtain ⟨_, ⟨dL⟩⟩ := blockUnitriangularQuotient_polynomial wL U hΔ hε hGen eL heL
  obtain ⟨_, ⟨dR⟩⟩ := blockUnitriangularQuotient_polynomial w U hΔ hε hGen eR heR
  letI : IsDomain LQ := Equiv.isDomain dL.symm.toRingEquiv
  letI : IsDomain RQ := Equiv.isDomain dR.symm.toRingEquiv
  letI : Algebra.FiniteType k Q := Algebra.FiniteType.of_surjective inferInstance (π : H →ₐ[k] Q) hπ
  letI : Algebra.FiniteType k LQ := Algebra.FiniteType.of_surjective inferInstance
    (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal wL U.val)) Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType k RQ := Algebra.FiniteType.of_surjective inferInstance
    (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w U.val)) Ideal.Quotient.mk_surjective
  letI : IsDomain (Q ⊗[k] LQ) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (Q ⊗[k] RQ) := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType Q (Q ⊗[k] LQ) := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType Q (Q ⊗[k] RQ) := Algebra.FiniteType.baseChange (R := k) Q
  letI : Algebra.FiniteType k (Q ⊗[k] LQ) := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  letI : Algebra.FiniteType k (Q ⊗[k] RQ) := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  have hSpanL : Surjective fun z : (HopfLieVector k Q k) × (τ → k) × (σ → k) =>
      (∑ r, z.2.1 r • xR r) +
        hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) z.1 +
        ∑ r, z.2.2 r • xL r := by
    intro x
    obtain ⟨⟨q, l, r⟩, h⟩ := hSpan x
    refine ⟨(q, r, l), ?_⟩
    dsimp only at h ⊢
    calc
      _ = (∑ j, l j • xL j) + hopfLiePullback (π : H →ₐ[k] Q) (BialgHomClass.counitAlgHom_comp π) q +
          ∑ j, r j • xR j := by abel
      _ = _ := h
  have hL := mem_blockBorel_iff_exists_parameter wL U hΔ hε hGen π hπ
    (fun i j h => hBlock i j h) xR xL hxR hxL hSpanL
  have hR := mem_blockBorel_iff_exists_parameter w U hΔ hε hGen π hπ hBlock xL xR hxL hxR hSpan
  obtain ⟨P, hP, hZeros⟩ := exists_prime_vanishingIdeal_of_orbitProduct
    (blockBorelParameter wL U.val (π : H →ₐ[k] Q)) n
    (blockBorelParameter w U.val (π : H →ₐ[k] Q))
  refine ⟨P, hP, fun x => ?_⟩
  rw [hZeros]
  constructor
  · intro hx l hl r hr
    obtain ⟨p, hp⟩ := (hL l).mp hl
    obtain ⟨q, hq⟩ := (hR r).mp hr
    rw [← hp, ← hq]
    exact hx p q
  · intro hx p q
    exact hx _ ((hL _).mpr ⟨p, rfl⟩) _ ((hR _).mpr ⟨q, rfl⟩)

end

end EValuesFactorization
