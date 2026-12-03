import EValuesFactorization.BlockUnitriangularCoordinates
import EValuesFactorization.RootSubgroupScheme
import WideE.GaloisKernelReduction

/-! Polynomial exponentials inside the literal strict block Hopf quotients. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix Polynomial TensorProduct
universe u

variable {k H : Type u} {ι β : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι] [LinearOrder β]
  (w : ι → β) (U : (Matrix ι ι H)ˣ)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
  (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)

local notation "I" => blockUnitriangularIdeal w U.val
local notation "Q" => H ⧸ I
local notation "hI" => blockUnitriangularIdeal_isHopf w U hΔ hε

include hGen in
/-- A strict block tangent exponentiates into its actual Hopf quotient.
The same polynomial map has the exponential matrix, the zero specialization,
and the additive comultiplication. -/
theorem exists_blockUnitriangularRootCoordinates
    (x : HopfLieVector k H k)
    (hx : ∀ i j, ¬w i < w j → hopfCotangentMatrix U.val x i j = 0) :
    letI : HopfAlgebra k Q := (hI).quotientHopf
    let α := Ideal.Quotient.mkₐ k I
    ∃ γ : Q →ₐ[k] k[X],
      (∀ t : k, U.val.map (((Polynomial.aeval t).comp γ).comp α) =
        IsNilpotent.exp (t • hopfCotangentMatrix U.val x)) ∧
      (Polynomial.aeval (0 : k)).comp γ = Bialgebra.counitAlgHom k Q ∧
      ∀ a : Q, Algebra.TensorProduct.map γ γ (Coalgebra.comul (R := k) a) =
        Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) +
          (1 : k[X]) ⊗ₜ[k] (Polynomial.X : k[X])) (γ a) := by
  letI : HopfAlgebra k Q := (hI).quotientHopf
  letI : Group (Q →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let α : H →ₐc[k] Q := (hI).quotientBialgHom
  obtain ⟨g, hg, hAdd, hMat⟩ := exists_additiveMatrixSubgroup_of_strictBlocks w U hΔ hε hGen x hx
  let γ := blockUnitriangularPointLift w U.val g hg
  have hγ : γ.comp (α : H →ₐ[k] Q) = g :=
    AlgHom.ext (blockUnitriangularPointLift_mk w U.val g hg)
  have hAdd' (r s : k) : (Polynomial.aeval (r + s)).comp γ =
      hopfPointMul ((Polynomial.aeval r).comp γ) ((Polynomial.aeval s).comp γ) := by
    let f := hopfPointPrecompose (A := k) α
    apply hopfPointPrecompose_injective α (Ideal.Quotient.mkₐ_surjective k I)
    change f ((Polynomial.aeval (r + s)).comp γ) =
      f (((Polynomial.aeval r).comp γ) * ((Polynomial.aeval s).comp γ))
    rw [map_mul]
    have hf (t : k) : f ((Polynomial.aeval t).comp γ) = (Polynomial.aeval t).comp g := by
      change ((Polynomial.aeval t).comp γ).comp (α : H →ₐ[k] Q) = _
      rw [AlgHom.comp_assoc, hγ]
    simpa only [hf] using hAdd r s
  refine ⟨γ, ?_, ?_, polynomialHopfMap_comul_of_pointwise γ hAdd'⟩
  · intro t
    change U.val.map (((Polynomial.aeval t).comp γ).comp (α : H →ₐ[k] Q)) = _
    rw [AlgHom.comp_assoc, hγ]
    exact hMat t
  · let z := (Polynomial.aeval (0 : k)).comp γ
    change z = (1 : Q →ₐ[k] k)
    have hz : z = z * z := by simpa only [zero_add] using hAdd' 0 0
    exact (mul_left_cancel ((mul_one z).trans hz)).symm

end

end EValuesFactorization
