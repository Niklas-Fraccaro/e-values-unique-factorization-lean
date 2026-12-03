import EValuesFactorization.BlockTorusConjugation
import WideE.HopfQuotientBaseChange
import WideE.HopfLieBaseChange

/-! The scalar extension of the strict block quotient is the strict block
quotient of the extended matrix, with its identical defining equations. -/

noncomputable section

open WideE
open scoped Matrix TensorProduct

namespace EValuesFactorization

variable {k J H ι β : Type*} [Field k] [Field J] [Algebra k J] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [LinearOrder β]

attribute [local instance] hopfScalarExtension

local notation "HΩ" => (J ⊗[k] H)

/-- Extending the coefficients of the block equations gives the same block
equations in the extended matrix. -/
theorem blockUnitriangularIdeal_baseChange (w : ι → β) (U : Matrix ι ι H) :
    (blockUnitriangularIdeal w U).map (Algebra.TensorProduct.includeRight : H →ₐ[k] HΩ).toRingHom =
      blockUnitriangularIdeal w (U.map (Algebra.TensorProduct.includeRight : H →ₐ[k] HΩ)) := by
  let r : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
  rw [blockUnitriangularIdeal, Ideal.map_span, blockUnitriangularIdeal]
  congr 1
  ext z
  have hEqn (i j : ι) :
      r (U i j - (1 : Matrix ι ι H) i j) = r (U i j) - (1 : Matrix ι ι HΩ) i j := by
    rw [map_sub r, Matrix.one_apply, Matrix.one_apply, apply_ite r, map_one, map_zero]
  constructor
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    refine ⟨i, j, h, ?_⟩
    exact (hEqn i j).symm
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨_, ⟨i, j, h, rfl⟩, ?_⟩
    exact hEqn i j

set_option maxHeartbeats 2600000 in
/-- Diagonal conjugation over the larger field acts on the scalar extension of
the original strict block quotient. -/
theorem exists_scalarExtendedBlockAlgEquiv_of_diagonalConjugation
    (w : ι → β) (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (p : HΩ →ₐ[J] J) (a b : ι → J) :
    letI : Group (HΩ →ₐ[J] J) := hopfPointGroup
    let r : H →ₐ[k] HΩ := Algebra.TensorProduct.includeRight
    let V := U.map r.toRingHom.mapMatrix.toMonoidHom
    let I := blockUnitriangularIdeal w U.val
    let hI := blockUnitriangularIdeal_isHopf w U hΔ hε
    letI : HopfAlgebra k (H ⧸ I) := hI.quotientHopf
    let AΩ := J ⊗[k] (H ⧸ I)
    let π : HΩ →ₐ[J] AΩ := scalarExtendBialgHom (F := J) hI.quotientBialgHom
    let pA := (Algebra.ofId J AΩ).comp p
    letI : Group (HΩ →ₐ[J] AΩ) := hopfPointGroup
    V.val.map p = Matrix.diagonal a → V.val.map (p⁻¹ : HΩ →ₐ[J] J) = Matrix.diagonal b →
    ∃ c : AΩ ≃ₐ[J] AΩ, c.toAlgHom.comp π = pA * π * pA⁻¹ := by
  letI : Group (HΩ →ₐ[J] J) := hopfPointGroup
  intro r V I hI
  letI : HopfAlgebra k (H ⧸ I) := hI.quotientHopf
  intro AΩ π pA
  letI : Group (HΩ →ₐ[J] AΩ) := hopfPointGroup
  intro ha hb
  obtain ⟨hΔV, hεV⟩ := hopfMatrixRelations_baseChange (F := J) U.val hΔ hε
  let I' := blockUnitriangularIdeal w V.val
  let hI' := blockUnitriangularIdeal_isHopf w V hΔV hεV
  let R := HΩ ⧸ I'
  letI : HopfAlgebra J R := hI'.quotientHopf
  letI : Group (HΩ →ₐ[J] R) := hopfPointGroup
  let q : HΩ →ₐ[J] R := Ideal.Quotient.mkₐ J I'
  let e := (hopfQuotientBaseChange hI hI' (blockUnitriangularIdeal_baseChange (J := J) w U.val)).symm.toAlgEquiv
  have hq : e.toAlgHom.comp q = π := by
    apply Algebra.TensorProduct.ext'
    intro a x
    exact hopfQuotientBaseChange_symm_mk_tmul hI hI'
      (blockUnitriangularIdeal_baseChange (J := J) w U.val) a x
  obtain ⟨f, hf⟩ := exists_blockAlgebraEquiv_of_diagonalConjugation w V hΔV hεV p a b ha hb
  let z := (Algebra.ofId J R).comp p
  let C : (HΩ →ₐ[J] R) →* (HΩ →ₐ[J] AΩ) := {
    toFun := e.toAlgHom.comp
    map_one' := hopfPointOne_postcompose (H := HΩ) e.toAlgHom
    map_mul' := fun x y => hopfPointMul_postcompose e.toAlgHom x y }
  have hCz : C z = pA := AlgHom.ext fun x => e.commutes (p x)
  let c := (e.symm.trans f).trans e
  refine ⟨c, ?_⟩
  calc
    c.toAlgHom.comp π = C (f.toAlgHom.comp q) := by
      rw [← hq]
      apply AlgHom.ext
      intro x
      change e (f (e.symm (e (q x)))) = e (f (q x))
      rw [e.symm_apply_apply]
    _ = C (z * q * z⁻¹) := congrArg C hf
    _ = pA * π * pA⁻¹ := by rw [map_mul C, map_mul C, map_inv C, hCz, show C q = π from hq]

end EValuesFactorization
