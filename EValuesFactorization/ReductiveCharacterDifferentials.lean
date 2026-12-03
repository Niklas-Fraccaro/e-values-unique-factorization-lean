import EValuesFactorization.CharacterHopfAlgebra
import WideE.HopfMatrixBlocks
import WideE.BlockDiagonalGeneratingMatrix
import WideE.ReductiveBlockQuotient
import Stage15DeterminantNonvanishing

/-! Determinant characters detect central tangents of the reductive block quotient. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra WideE StrictEUnit
open scoped TensorProduct Matrix

section Determinant

variable {k H ι : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  (U : Matrix ι ι H)
  (hΔ : ∀ i j, Coalgebra.comul (R := k) (U i j) = ∑ l, U i l ⊗ₜ[k] U l j)
  (hε : ∀ i j, Coalgebra.counit (R := k) (U i j) = if i = j then 1 else 0)

/-- The determinant of a Hopf matrix is a normalized grouplike unit. -/
def hopfMatrixDetCharacter : normalizedGrouplikeUnits (k := k) (H := H) := by
  let u : Hˣ := Units.map (Matrix.detMonoidHom : Matrix ι ι H →* H) (hopfMatrixUnitOfRelations U hΔ hε)
  refine ⟨u, (mem_normalizedGrouplikeUnits (k := k) u).mpr ⟨?_, ?_⟩⟩
  · let Δ := (Bialgebra.comulAlgHom k H).toRingHom
    let L : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
    let R : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
    have hM : Δ.mapMatrix U = L.toRingHom.mapMatrix U * R.toRingHom.mapMatrix U := by
      ext i j
      change Coalgebra.comul (R := k) (U i j) = ∑ l,
        ((U i l) ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] U l j)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact hΔ i j
    change Δ U.det = U.det ⊗ₜ[k] U.det
    rw [RingHom.map_det, hM, Matrix.det_mul, ← RingHom.map_det L.toRingHom, ← RingHom.map_det R.toRingHom]
    change (U.det ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] U.det) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · let ε := (Bialgebra.counitAlgHom k H).toRingHom
    have hOne : ε.mapMatrix U = 1 := Matrix.ext fun i j => (hε i j).trans (Matrix.one_apply).symm
    change ε U.det = 1
    rw [RingHom.map_det, hOne, Matrix.det_one]

@[simp] theorem hopfMatrixDetCharacter_val : ((hopfMatrixDetCharacter U hΔ hε).val : H) = U.det :=
  rfl

/-- The differential of a determinant character at the identity is the
matrix trace of the tangent. -/
theorem counit_derivation_hopfMatrixDetCharacter
    (D : hopfInvariantDerivations k H) :
    Bialgebra.counitAlgHom k H (D.val ((hopfMatrixDetCharacter U hΔ hε).val : H)) =
      (hopfLieMatrix U D).trace := by
  let ε := (Bialgebra.counitAlgHom k H).toRingHom
  let N := hopfLieMatrix U D
  let V := (algebraMap k H).mapMatrix N
  have hOne : ε.mapMatrix U = 1 := Matrix.ext fun i j => (hε i j).trans (Matrix.one_apply).symm
  have hMatrix : matrixDerivative D.val U = U * V := by
    ext i j
    exact hopfInvariantDerivation_matrixCoefficient U hΔ D i j
  have hTrans : matrixDerivative D.val U.transpose = V.transpose * U.transpose := by
    rw [← Matrix.transpose_mul, ← hMatrix]
    rfl
  have hDet := derivation_det_eq_trace_mul D.val V.transpose U.transpose hTrans
  rw [Matrix.det_transpose, Matrix.trace_transpose] at hDet
  rw [hopfMatrixDetCharacter_val, hDet, map_mul]
  have hValue : ε U.det = 1 := by rw [RingHom.map_det, hOne, Matrix.det_one]
  change ε V.trace * ε U.det = N.trace
  rw [hValue, mul_one]
  simp only [Matrix.trace, map_sum, V, RingHom.mapMatrix_apply, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (Bialgebra.counitAlgHom k H).commutes (N i i)

end Determinant

section BlockQuotient

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule (hopfInvariantDerivations k H) V] [LieModule k (hopfInvariantDerivations k H) V]

local notation "𝔤" => hopfInvariantDerivations k H

set_option maxHeartbeats 1500000 in
/-- On the quotient given by the irreducible diagonal blocks, a central
tangent which annihilates all characters is zero. -/
theorem blockDiagonal_characterDifferentials_separate_center
    {n : ℕ} (s : RelSeries (fun P Q : LieSubmodule k 𝔤 V => P ⋖ Q))
    (v : Basis (Fin n) k V) (b : Fin n → Fin s.length)
    (hSpan : ∀ t : Fin (s.length + 1),
      Submodule.span k (v '' {i | (b i).val < t.val}) = (s t).toSubmodule)
    (M : Matrix (Fin n) (Fin n) H)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (M i j) = if i = j then 1 else 0)
    (hUpper : M.BlockTriangular b)
    (hLie : ∀ D : 𝔤, LinearMap.toMatrix v v (LieModule.toEnd k 𝔤 V D) = hopfLieMatrix M D) :
    let Q := blockDiagonalAlgebra (k := k) b M
    letI := (blockDiagonalAlgebra_isHopf b M hΔ hUpper).hopfAlgebra
    let L := hopfInvariantDerivations k Q
    ∀ (D : L), D ∈ center k L →
      (∀ χ : normalizedGrouplikeUnits (k := k) (H := Q),
        Bialgebra.counitAlgHom k Q (D.val (χ.val : Q)) = 0) → ∀ x : Q, (D.val x).1 = (0 : H) := by
  letI := (blockDiagonalAlgebra_isHopf b M hΔ hUpper).hopfAlgebra
  intro Q L D hCenter hCharacters
  letI : Algebra.FiniteType k Q := blockDiagonalAlgebra_finiteType b M
  letI : FiniteDimensional k (HopfCotangent k Q) := hopfCotangent_finiteDimensional k Q
  letI : FiniteDimensional k L := (hopfLieVectorInvariantDerivations (k := k) (H := Q)).finiteDimensional
  suffices h : D = (0 : hopfInvariantDerivations k Q) from
    fun x => congrArg (fun E : hopfInvariantDerivations k Q => (E.val x).1) h
  apply blockDiagonalQuotientLieActions_faithful b M hΔ hε hUpper D
  intro t x
  let W := diagonalBlockIndices b t → k
  let ρ := blockDiagonalQuotientLieAction b M hΔ hUpper t
  letI := LieRingModule.compLieHom W ρ
  letI := LieModule.compLieHom W ρ
  letI : FiniteDimensional k W := by
    change FiniteDimensional k (diagonalBlockIndices b t → k)
    infer_instance
  letI : LieModule.IsIrreducible k L W :=
    blockDiagonalQuotientLieAction_irreducible s v b hSpan M hΔ hUpper hLie t
  obtain ⟨c, hc⟩ := exists_radical_toEnd_eq_smul (k := k) (L := L) (V := W)
    ⟨D, center_le_radical k L hCenter⟩
  let U := blockDiagonalQuotientMatrix (k := k) b M t
  have hScalar : hopfLieMatrix U D = Matrix.diagonal (fun _ => c) := by
    ext i j
    have h := LinearMap.congr_fun hc (Pi.single j 1)
    change ρ D (Pi.single j 1) = (c • LinearMap.id) (Pi.single j 1) at h
    rw [show ρ D (Pi.single j 1) = hopfLieMatrix U D *ᵥ Pi.single j 1 from
      blockDiagonalQuotientLieAction_apply b M hΔ hUpper t _ D] at h
    have hij := congrFun h i
    rw [Matrix.mulVec_single_one] at hij
    by_cases h : i = j
    · subst j
      simpa only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, Matrix.diagonal_apply_eq] using hij
    · simpa only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.single_eq_of_ne h,
        smul_zero, Matrix.diagonal_apply_ne _ h] using hij
  let χ := hopfMatrixDetCharacter U (blockDiagonalQuotientMatrix_comul b M hΔ hUpper t)
    (blockDiagonalQuotientMatrix_counit b M hΔ hUpper hε t)
  have hTrace := counit_derivation_hopfMatrixDetCharacter U
    (blockDiagonalQuotientMatrix_comul b M hΔ hUpper t)
    (blockDiagonalQuotientMatrix_counit b M hΔ hUpper hε t) D
  rw [show Bialgebra.counitAlgHom k Q (D.val (χ.val : Q)) = 0 from hCharacters χ,
    hScalar, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hTrace
  funext i
  letI : Nonempty (diagonalBlockIndices b t) := ⟨i⟩
  have hCard : (Fintype.card (diagonalBlockIndices b t) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hZero : c = 0 := (mul_eq_zero.mp hTrace.symm).resolve_left hCard
  have hx := congrFun (LinearMap.congr_fun hc x) i
  change (ρ D x) i = (c • x) i at hx
  simpa only [hZero, zero_smul] using hx

end BlockQuotient

end

end EValuesFactorization
