import EValuesFactorization.SimultaneousIdempotentMatrices
import EValuesFactorization.SplitTorusCoefficientProjectors
import WideE.MatrixFlagRefinement

/-! A split torus closed in the affine group admits a faithful diagonal matrix realization in a weight basis. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped Matrix TensorProduct

variable {k H Λ ι : Type*} [Field k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [CommGroup Λ] [Fintype ι] [DecidableEq ι]

local notation "T" => MonoidAlgebra k Λ

omit [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [DecidableEq ι] in
private theorem torusCoefficientMatrix_mul_scalar_left
    (M : Matrix ι ι k) (N : Matrix ι ι T) (a : Λ) :
    torusCoefficientMatrix (M.map (algebraMap k T) * N) a = M * torusCoefficientMatrix N a := by
  apply Matrix.ext
  intro i j
  change (Finsupp.lapply a : T →ₗ[k] k) (∑ j', (algebraMap k T) (M i j') * N j' j) =
    ∑ j', M i j' * (N j' j) a
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j' _
  change ((algebraMap k T) (M i j') * N j' j) a = _
  rw [← Algebra.smul_def]
  rfl

omit [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [DecidableEq ι] in
private theorem torusCoefficientMatrix_mul_scalar_right
    (M : Matrix ι ι T) (N : Matrix ι ι k) (a : Λ) :
    torusCoefficientMatrix (M * N.map (algebraMap k T)) a = torusCoefficientMatrix M a * N := by
  apply Matrix.ext
  intro i j
  change (Finsupp.lapply a : T →ₗ[k] k) (∑ j', M i j' * (algebraMap k T) (N j' j)) =
    ∑ j', (M i j') a * N j' j
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j' _
  change (M i j' * (algebraMap k T) (N j' j)) a = _
  rw [mul_comm (M i j'), ← Algebra.smul_def]
  change N j' j * (M i j') a = _
  rw [mul_comm]

set_option maxHeartbeats 2600000 in
/-- The torus weights of a faithful generating matrix give the whole
character group, and their monomials are exactly the diagonal entries in
a suitable basis of that same representation. -/
theorem exists_splitTorus_weightBasis_of_generatingMatrix
    (U : (Matrix ι ι H)ˣ)
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (U.val i j) = ∑ l, U.val i l ⊗ₜ[k] U.val l j)
    (hε : ∀ i j, Coalgebra.counit (R := k) (U.val i j) = if i = j then 1 else 0)
    (hGen : Algebra.adjoin k (Set.range fun ij : ι × ι => U.val ij.1 ij.2) = ⊤)
    (π : H →ₐc[k] T) (hπ : Surjective π) :
    ∃ (P : (Matrix ι ι k)ˣ) (w : ι → Λ),
      (∀ i j, π ((conjugateMatrixUnit P U).val i j) = if i = j then MonoidAlgebra.of k Λ (w i) else 0) ∧
      Subgroup.closure (Set.range w) = ⊤ := by
  classical
  let M := U.map (π : H →ₐ[k] T).toRingHom.mapMatrix.toMonoidHom
  let X := torusCoefficientMatrix M.val
  have hComul (U' : Matrix ι ι H)
      (h : ∀ i j, Coalgebra.comul (R := k) (U' i j) = ∑ l, U' i l ⊗ₜ[k] U' l j)
      (i j : ι) :
      Coalgebra.comul (R := k) (π (U' i j)) = ∑ l, π (U' i l) ⊗ₜ[k] π (U' l j) := by
    have he := (CoalgHomClass.map_comp_comul_apply (R := k) π (U' i j)).symm
    rw [h, map_sum] at he
    simpa only [Algebra.TensorProduct.map_tmul] using he
  have hMul (a b : Λ) : X a * X b = if a = b then X a else 0 :=
    torusCoefficientMatrix_mul M.val (hComul U.val hΔ) a b
  have hComm (a b : Λ) : Commute (X a) (X b) := by
    change X a * X b = X b * X a
    by_cases h : a = b
    · subst b
      rfl
    · rw [hMul, hMul, if_neg h, if_neg (Ne.symm h)]
  have hIdem (a : Λ) : X a * X a = X a := by rw [hMul, if_pos rfl]
  obtain ⟨P, z, hP⟩ := exists_matrixUnit_diagonalizing_idempotents X hComm hIdem
  let V := conjugateMatrixUnit P U
  obtain ⟨hVΔ, hVε⟩ := conjugateMatrixUnit_hopf P U hΔ hε
  have hVGen := conjugateMatrixUnit_generating P U hGen
  have hCoeff (a : Λ) :
      torusCoefficientMatrix (V.val.map (π : H →ₐ[k] T)) a = Matrix.diagonal (fun i => z i a) := by
    have hMap := congrArg Units.val (conjugateMatrixUnit_map P U (π : H →ₐ[k] T))
    have hEq : V.val.map (π : H →ₐ[k] T) =
        P.inv.map (algebraMap k T) * M.val * P.val.map (algebraMap k T) := hMap
    rw [hEq, torusCoefficientMatrix_mul_scalar_right, torusCoefficientMatrix_mul_scalar_left]
    exact hP a
  have hOff (i j : ι) (hij : i ≠ j) : π (V.val i j) = 0 := by
    apply Finsupp.ext
    intro a
    have h := congrArg (fun M : Matrix ι ι k => M i j) (hCoeff a)
    change (π (V.val i j)) a = (Matrix.diagonal (fun i => z i a)) i j at h
    rwa [Matrix.diagonal_apply_ne _ hij] at h
  have hDiagonal (i : ι) : ∃ a : Λ, MonoidAlgebra.of k Λ a = π (V.val i i) := by
    apply exists_monoidAlgebra_of_of_grouplike
    · rw [hComul V.val hVΔ, Finset.sum_eq_single i]
      · intro j _ hj
        rw [hOff j i hj, TensorProduct.tmul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · rw [CoalgHomClass.counit_comp_apply (R := k), hVε, if_pos rfl]
  choose w hw using hDiagonal
  have hDiag (i j : ι) : π (V.val i j) = if i = j then MonoidAlgebra.of k Λ (w i) else 0 := by
    split_ifs with h
    · subst j
      exact (hw i).symm
    · exact hOff i j h
  let W := Subgroup.closure (Set.range w)
  let f : MonoidAlgebra k W →ₐ[k] T := MonoidAlgebra.mapDomainAlgHom k k W.subtype
  have hLe : Algebra.adjoin k (Set.range fun ij : ι × ι => V.val ij.1 ij.2) ≤ f.range.comap (π : H →ₐ[k] T) := by
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change π (V.val i j) ∈ f.range
    rw [hDiag]
    split_ifs
    · let a : W := ⟨w i, Subgroup.subset_closure (Set.mem_range_self i)⟩
      refine ⟨MonoidAlgebra.of k W a, ?_⟩
      change Finsupp.mapDomain W.subtype (Finsupp.single a 1) = Finsupp.single (w i) 1
      rw [Finsupp.mapDomain_single]
      rfl
    · exact f.range.zero_mem
  have hSurj : Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := hπ x
    apply hLe
    rw [hVGen]
    simp
  refine ⟨P, w, hDiag, top_unique ?_⟩
  intro a _
  by_contra ha
  obtain ⟨x, hx⟩ := hSurj (MonoidAlgebra.of k Λ a)
  have hNotRange : a ∉ Set.range W.subtype := fun ⟨y, hy⟩ => ha (hy ▸ y.prop)
  have hZero : (f x) a = 0 := Finsupp.mapDomain_notin_range x a hNotRange
  rw [hx] at hZero
  exact one_ne_zero ((Finsupp.single_eq_same).symm.trans hZero)

end

end EValuesFactorization
