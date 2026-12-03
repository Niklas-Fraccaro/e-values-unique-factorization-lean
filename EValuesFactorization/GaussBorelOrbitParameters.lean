import EValuesFactorization.BlockBorelPoints
import WideE.HopfProductDerivative

/-! The two closed subgroup factors give the literal parameter ring of a block Borel. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct
universe u

variable {k H Q : Type u} {ι β σ τ : Type*} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing Q]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-- Multiply the Cartan factor by the strict block factor over their actual tensor ring. -/
def blockBorelOrbitParameter [Algebra k Q] (w : ι → β) (M : Matrix ι ι H) (π : H →ₐ[k] Q) :
    H →ₐ[k] (Q ⊗[k] (H ⧸ blockUnitriangularIdeal w M)) :=
  hopfPointMul (Algebra.TensorProduct.includeLeft.comp π)
    (Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k (blockUnitriangularIdeal w M)))

set_option maxHeartbeats 1300000 in
/-- Closed points of the Borel parameters give precisely the actual Borel points. -/
theorem mem_blockBorel_iff_exists_orbitParameter [CharZero k] [IsAlgClosed k]
    [IsDomain H] [Algebra.FiniteType k H] [HopfAlgebra k Q] [IsDomain Q] [Fintype σ] [Fintype τ]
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
    (p : H →ₐ[k] k) :
    p ∈ blockTriangularPoints (k := k) w U hΔ hε ↔
      ∃ q : (Q ⊗[k] (H ⧸ blockUnitriangularIdeal w U.val)) →ₐ[k] k,
        q.comp (blockBorelOrbitParameter w U.val (π : H →ₐ[k] Q)) = p := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let B : Subgroup (H →ₐ[k] k) := blockTriangularPoints (k := k) w U hΔ hε
  let I := blockUnitriangularIdeal w U.val
  let A := Q ⊗[k] (H ⧸ I)
  let L : Q →ₐ[k] A := Algebra.TensorProduct.includeLeft
  let R : (H ⧸ I) →ₐ[k] A := Algebra.TensorProduct.includeRight
  let qR := Ideal.Quotient.mkₐ k I
  let f := blockBorelOrbitParameter w U.val (π : H →ₐ[k] Q)
  have hEval (q : A →ₐ[k] k) :
      q.comp f = hopfPointMul ((q.comp L).comp (π : H →ₐ[k] Q)) ((q.comp R).comp qR) := by
    change q.comp (hopfPointMul (L.comp (π : H →ₐ[k] Q)) (R.comp qR)) = _
    rw [hopfPointMul_postcompose, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  constructor
  · intro hp
    obtain ⟨d, r, h⟩ := exists_blockBorel_factorization w U hΔ hε hGen π hπ hBlock
      xL xR hxL hxR hSpan p hp
    let q := tensorPoint d r
    have hL : q.comp L = d := by
      apply AlgHom.ext
      intro a
      change tensorPoint d r (a ⊗ₜ[k] (1 : H ⧸ I)) = _
      rw [tensorPoint_tmul, map_one, mul_one]
    have hR : q.comp R = r := by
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
    have hr : (q.comp R).comp qR ∈ B :=
      ((blockUnitriangular_quotientMatrix (k := k) w U).map (q.comp R).toRingHom).1
    exact B.mul_mem hd hr

end

end EValuesFactorization
