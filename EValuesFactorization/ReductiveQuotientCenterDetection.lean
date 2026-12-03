import EValuesFactorization.CompatibleReductiveQuotientTower
import EValuesFactorization.ReductiveCharacterDifferentials

/-! Choose the actual reductive quotient together with the determinant
characters of its original irreducible blocks. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

/-- Every central tangent in the chosen quotient is detected by the
differential of a normalized character. -/
def UnitriangularKernelQuotient.CharactersDetectCenter (Q : UnitriangularKernelQuotient k H) : Prop :=
  letI : HopfAlgebra k Q.base := Q.isHopf.hopfAlgebra
  let L := hopfInvariantDerivations k Q.base
  ∀ D : L, D ∈ center k L →
    (∀ χ : normalizedGrouplikeUnits (k := k) (H := Q.base),
      Bialgebra.counitAlgHom k Q.base (D.val (χ.val : Q.base)) = 0) →
    D = 0

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The literal irreducible-block quotient provides its reductive matrix
data, its unitriangular kernel, and the characters detecting its center. -/
theorem UnitriangularKernelQuotient.exists_reductiveMatrixData_detects_center :
    ∃ Q : UnitriangularKernelQuotient k H, Q.HasReductiveMatrixData ∧ Q.CharactersDetectCenter := by
  obtain ⟨n, W, hΔ, hε, hGen⟩ := exists_generatingHopfMatrix k H
  letI := LieRingModule.compLieHom (Fin n → k) (hopfMatrixLieAction W.val hΔ)
  letI := LieModule.compLieHom (Fin n → k) (hopfMatrixLieAction W.val hΔ)
  obtain ⟨s, v, b, _, _, hmono, hSpan, hUpper, hΔV, hεV, hGenV⟩ :=
    exists_hopfMatrix_adapted_to_lieCompositionFlag W hΔ hε hGen
  let V := conjugateMatrixUnit (flagBasisMatrix v) W
  let C := blockDiagonalAlgebra (k := k) b V.val
  let hC := blockDiagonalAlgebra_isHopf b V.val hΔV hUpper
  letI : HopfAlgebra k C := hC.hopfAlgebra
  let q := hC.bialgHom
  let K := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf q).quotientHopf
  let U : UnitriangularHopfPresentation k K n :=
    blockDiagonalKernelUnitriangularPresentation b V hΔV hεV hUpper hmono hGenV
  let Q : UnitriangularKernelQuotient k H :=
    ⟨C, hC, blockDiagonalAlgebra_finiteType b V.val, ⟨n, ⟨U⟩⟩⟩
  let hLie := hopfMatrixLieAction_toMatrix W hΔ v
  have hK := blockDiagonalQuotient_derived_isKilling_and_isCompl_center s v b hSpan
    V.val hΔV hεV hUpper hLie
  have hZ := blockDiagonalQuotientGeneratingMatrix_center_diagonal s v b hSpan
    V.val hΔV hεV hUpper hLie
  obtain ⟨hΔC, hεC⟩ := blockDiagonalQuotientGeneratingMatrix_relations b V.val hΔV hUpper hεV
  let Z : FiniteHopfMatrix k C (blockDiagonalGeneratingIndex b) :=
    ⟨blockDiagonalQuotientGeneratingUnit b V.val hΔV hUpper hεV, hΔC, hεC⟩
  let R : FiniteHopfMatrix k H (Fin n) := ⟨V, hΔV, hεV⟩
  refine ⟨Q, ⟨⟨_, hK.1, hK.2⟩,
    ⟨_, inferInstance, inferInstance, Z, blockDiagonalQuotientGeneratingMatrix_generates b V.val hΔV hUpper, hZ⟩,
    n, R, hGenV, ?_⟩, ?_⟩
  · intro D hD
    change hopfInvariantDerivationsMap q D = 0 at hD
    obtain ⟨L, hL⟩ := (hopfInvariantDerivationsMap_exact_kernel q D).mp hD
    let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
    change IsNilpotent (hopfLieMatrix R.matrix.val D)
    rw [← hL, ← FiniteHopfMatrix.map_tangent R π]
    have hMatrix : (R.map π).matrix.val = U.matrix.val := by ext i j; rfl
    rw [hMatrix]
    exact U.tangentMatrix_nilpotent L
  · intro D hCenter hCharacters
    apply Subtype.ext
    apply Derivation.ext
    intro a
    apply Subtype.ext
    exact blockDiagonal_characterDifferentials_separate_center s v b hSpan V.val hΔV hεV
      hUpper hLie D hCenter hCharacters a

end

end EValuesFactorization
