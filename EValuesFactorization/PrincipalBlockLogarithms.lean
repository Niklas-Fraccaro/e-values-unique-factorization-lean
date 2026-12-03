import EValuesFactorization.PrincipalRootFiltration
import EValuesFactorization.RankOneDiagonal
import WideE.HopfLieMatrix

/-! Strict logarithms of the actual faithful matrix group come from the negative root span. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE
open scoped Matrix TensorProduct

variable {k H L ι : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "g" => hopfInvariantDerivations k H
local notation "Mat" => Matrix ι ι k

omit [CharZero k] [DecidableEq ι] in
private def strictUpperPart (w : ι → ℤ) : Mat →ₗ[k] Mat where
  toFun M := Matrix.of fun i j => if w i < w j then M i j else 0
  map_add' X Y := by
    ext i j
    change (if w i < w j then X i j + Y i j else 0) =
      (if w i < w j then X i j else 0) + (if w i < w j then Y i j else 0)
    split_ifs <;> simp
  map_smul' t X := by
    ext i j
    change (if w i < w j then t • X i j else 0) = t • (if w i < w j then X i j else 0)
    split_ifs <;> simp

omit [CharZero k] [Fintype ι] [DecidableEq ι] in
private theorem strictUpperPart_apply (w : ι → ℤ) (M : Mat) (i j : ι) :
    strictUpperPart w M i j = if w i < w j then M i j else 0 :=
  rfl

set_option maxHeartbeats 2300000 in
/-- In a faithful principal weight basis, every strict upper tangent belongs
to the image of the sum of the negative root spaces. -/
theorem exists_negativeRootLogarithm_of_strictUpper
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (F : L →ₗ⁅k⁆ g) (b : (Φ).Base) (w : ι → ℤ)
    (hDiag : hopfLieMatrix U.val (F (principalCartanElement b : L)) = Matrix.diagonal (fun i => (w i : k)))
    (hCompl : ∀ D : g, ∃ d z, z ∈ center k g ∧ D = F d + z)
    (D : g) (hD : ∀ i j, ¬w i < w j → hopfLieMatrix U.val D i j = 0) :
    ∃ x ∈ ⨆ i : {i : C.root // -(Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      (rootSpace C (((Φ).root i.val : C →ₗ[k] k) : C → k)).toSubmodule,
      F x = D := by
  classical
  let T := hopfLieMatrixHom U.val hΔ
  let φ := T.toLinearMap.comp F.toLinearMap
  let h : L := principalCartanElement b
  let B := kostantWeightFiltration (k := k) h 1
  let proj := strictUpperPart (k := k) w
  have hN (d : L) : proj (φ d) ∈ B.map φ := by
    have hd : d ∈ ⨆ n, principalWeightSpace b n :=
      (iSup_principalWeightSpace_eq_top b).symm ▸ (Submodule.mem_top : d ∈ ⊤)
    refine Submodule.iSup_induction (motive := fun d => proj (φ d) ∈ B.map φ)
      (principalWeightSpace b) hd ?_ ?_ ?_
    · intro n v hv
      have hvLie : ⁅h, v⁆ = ((2 * n : ℤ) : k) • v := Module.End.mem_eigenspace_iff.mp hv
      have hvMat : ⁅Matrix.diagonal (fun i => (w i : k)), φ v⁆ = ((2 * n : ℤ) : k) • φ v := by
        rw [← hDiag]
        change ⁅(T.comp F) h, (T.comp F) v⁆ = _ • (T.comp F) v
        rw [← LieHom.map_lie, hvLie, LieHom.map_smul]
      have hvEntry (i j : ι) (hij : φ v i j ≠ 0) : w i - w j = 2 * n :=
        weightDifference_of_diagonalBracket_entry_ne_zero w (φ v) (2 * n) hvMat i j hij
      by_cases hn : n < 0
      · have hFixed : proj (φ v) = φ v := by
          ext i j
          rw [strictUpperPart_apply]
          split_ifs with hij
          · rfl
          · symm
            by_contra ht
            have := hvEntry i j ht
            omega
        rw [hFixed]
        refine Submodule.mem_map.mpr ⟨v, ?_, rfl⟩
        let m := (-n).toNat
        have hm : (m : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have hmPos : 1 ≤ m := by omega
        have hGrade : principalWeightSpace b n = negativeEvenWeightSpace (k := k) h m := by
          change sl2WeightSpace (k := k) (M := L) h (2 * n) =
            sl2WeightSpace (k := k) (M := L) h (-(2 : ℤ) * (m : ℤ))
          rw [hm, mul_neg, neg_mul, neg_neg]
        exact negativeEvenWeightSpace_le_filtration h hmPos (hGrade ▸ hv)
      · have hZero : proj (φ v) = 0 := by
          ext i j
          rw [strictUpperPart_apply, Matrix.zero_apply]
          split_ifs with hij
          · by_contra ht
            have := hvEntry i j ht
            omega
          · rfl
        rw [hZero]
        exact Submodule.zero_mem _
    · change proj (φ 0) ∈ B.map φ
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    · intro v u hv hu
      rw [map_add, map_add]
      exact Submodule.add_mem _ hv hu
  have hZ (z : g) (hz : z ∈ center k g) : proj (T z) = 0 := by
    have hLie : ⁅F h, z⁆ = 0 := hz (F h)
    have hMat : ⁅Matrix.diagonal (fun i => (w i : k)), T z⁆ = ((0 : ℤ) : k) • T z := by
      rw [← hDiag]
      change ⁅T (F h), T z⁆ = _
      rw [← LieHom.map_lie, hLie, LieHom.map_zero, Int.cast_zero, zero_smul]
    ext i j
    rw [strictUpperPart_apply, Matrix.zero_apply]
    split_ifs with hij
    · by_cases hEntry : T z i j = 0
      · exact hEntry
      · exfalso
        have hDiff := weightDifference_of_diagonalBracket_entry_ne_zero (k := k) w (T z) (0 : ℤ) hMat i j hEntry
        omega
    · rfl
  have hFixed : proj (T D) = T D := by
    ext i j
    rw [strictUpperPart_apply]
    split_ifs with hij
    · rfl
    · exact (hD i j hij).symm
  obtain ⟨d, z, hz, hDz⟩ := hCompl D
  have hProjected : proj (T D) ∈ B.map φ := by
    rw [hDz, LieHom.map_add, map_add, hZ z hz, add_zero]
    exact hN d
  obtain ⟨x, hx, hx'⟩ := Submodule.mem_map.mp hProjected
  change x ∈ kostantWeightFiltration (k := k) (principalCartanElement b : L) 1 at hx
  rw [← iSup_negativeRootSpaces_eq_principalWeightFiltration b] at hx
  exact ⟨x, hx, hopfLieMatrixHom_injective U.val hΔ hGen (hx'.trans hFixed)⟩

end

end EValuesFactorization
