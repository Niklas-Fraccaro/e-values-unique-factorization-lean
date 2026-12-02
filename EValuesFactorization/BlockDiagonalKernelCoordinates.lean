import EValuesFactorization.HopfKernelMap
import EValuesFactorization.UnitriangularPolynomialCoordinates

/-! Polynomial logarithmic coordinates for the actual diagonal-block kernel. -/

namespace EValuesFactorization

noncomputable section

open WideE
open scoped Matrix TensorProduct BigOperators

universe u

section BlockDiagonal

variable {k H : Type u} {β : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [LinearOrder β]
  {n : ℕ} (b : Fin n → β) (U : (Matrix (Fin n) (Fin n) H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
  (hu : U.val.BlockTriangular b) (hb : Monotone b)
  (hGen : Algebra.adjoin k (Set.range fun ij : Fin n × Fin n => U.val ij.1 ij.2) = ⊤)

local notation "I" => blockDiagonalKernelIdeal b U.val hΔ hu
local notation "K" => H ⧸ I

/-- The literal matrix of the identity fiber generates a unitriangular Hopf presentation. -/
def blockDiagonalKernelUnitriangularPresentation :
    letI := (blockDiagonalKernelIdeal_isHopf b U.val hΔ hu).quotientHopf
    UnitriangularHopfPresentation k K n := by
  letI := (blockDiagonalKernelIdeal_isHopf b U.val hΔ hu).quotientHopf
  let π := Ideal.Quotient.mk I
  let W := Units.map (π.mapMatrix : Matrix (Fin n) (Fin n) H →+* Matrix (Fin n) (Fin n) K).toMonoidHom U
  obtain ⟨hD, he, hG⟩ := blockDiagonalKernelMatrix_relations b U.val hΔ hu hε hGen
  obtain ⟨ht, hd⟩ := blockDiagonalKernelMatrix_unitriangular b U.val hΔ hu hb hε
  exact ⟨W, hD, he, ht, hd, hG⟩

include hε hb hGen in
/-- The coordinate ring of the actual diagonal-block kernel is a finite polynomial algebra. -/
theorem exists_polynomialAlgebra_blockDiagonalKernel [CharZero k] [IsAlgClosed k] :
    ∃ d : ℕ, Nonempty (MvPolynomial (Fin d) k ≃ₐ[k] K) := by
  letI : HopfAlgebra k K := (blockDiagonalKernelIdeal_isHopf b U.val hΔ hu).quotientHopf
  let P := blockDiagonalKernelUnitriangularPresentation b U hΔ hε hu hb hGen
  letI : Algebra.FiniteType k K := P.finiteType
  letI : FiniteDimensional k (HopfCotangent k K) := hopfCotangent_finiteDimensional k K
  let e := hopfLieVectorInvariantDerivations (k := k) (H := K)
  letI : FiniteDimensional k (hopfInvariantDerivations k K) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  exact ⟨_, ⟨P.logarithmPolynomialEquiv (Module.finBasis k (hopfInvariantDerivations k K))⟩⟩

end BlockDiagonal

section Transition

variable {k Q A S B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [HopfAlgebra k S] [CommRing B] [HopfAlgebra k B]

/-- For actual kernel quotients the transition on logarithmic coordinates is
dual to the differential of the quotient map constructed from the ambient square. -/
theorem hopfKernelMap_logarithmCoordinates_natural
    (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)
    (hSquare : i.comp j = j'.comp r) {n m : ℕ} :
    let K := A ⧸ hopfKernelIdeal j
    let L := B ⧸ hopfKernelIdeal j'
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
    letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
    ∀ (P : UnitriangularHopfPresentation k K n) (P' : UnitriangularHopfPresentation k L m)
      (ℓ : Module.Dual k (hopfInvariantDerivations k K)),
      let F := hopfKernelMap j j' i r hSquare
      F (P.logarithmCoordinates ℓ) =
        P'.logarithmCoordinates (ℓ.comp (hopfInvariantDerivationsMap F).toLinearMap) := by
  intro K L P P' ℓ
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  exact P'.logarithmCoordinates_natural P (hopfKernelMap j j' i r hSquare) ℓ

end Transition

end

end EValuesFactorization
