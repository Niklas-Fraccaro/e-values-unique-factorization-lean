import EValuesFactorization.MatrixSpectralProjectors
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Basis

/-! A split matrix admits a basis adapted to its primary decomposition. -/

noncomputable section

open Function Polynomial
open scoped BigOperators Matrix

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [DecidableEq K]

private theorem iSup_matrix_primary_eq_top (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) :
    let f : Module.End K (ι → K) := Matrix.toLinAlgEquiv' M
    let s := M.charpoly.roots.toFinset
    ⨆ a : s, f.genEigenspace (a : K) (M.charpoly.roots.count (a : K)) = ⊤ := by
  classical
  let e := Matrix.toLinAlgEquiv' (R := K) (n := ι)
  let f : Module.End K (ι → K) := e M
  let s := M.charpoly.roots.toFinset
  let V (a : s) := f.genEigenspace (a : K) (M.charpoly.roots.count (a : K))
  obtain ⟨P, hP, hProj⟩ := exists_matrixSpectralProjectors_of_splits M hSplit
  have hSum : (∑ a : s, e (P a)) = 1 := by rw [← map_sum, hP, map_one]
  change ⨆ a, V a = ⊤
  apply top_unique
  intro v _
  have hv : (∑ a : s, (e (P a)) v) = v := by
    have h := congrArg (fun g : Module.End K (ι → K) => g v) hSum
    simpa only [LinearMap.sum_apply, Module.End.one_apply] using h
  rw [← hv]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.mem_iSup_of_mem a
  apply Module.End.mem_genEigenspace_nat.mpr
  have hNil := congrArg e (hProj a).2.2
  rw [map_mul, map_pow, map_sub, map_smul, map_one, map_zero] at hNil
  exact congrArg (fun g : Module.End K (ι → K) => g v) hNil

set_option maxHeartbeats 1300000 in
/-- In a constant primary basis, different characteristic roots lie in
different blocks. Subtracting a scalar on each block replaces every
primary annihilating factor by its translated factor. -/
theorem exists_matrix_primary_shift_basis (M : Matrix ι ι K)
    (hSplit : M.charpoly.Splits (RingHom.id K)) :
    let s := M.charpoly.roots.toFinset
    ∃ (U : (Matrix ι ι K)ˣ) (label : ι → s),
      let A := (↑U⁻¹ : Matrix ι ι K) * M * (↑U : Matrix ι ι K)
      (∀ i j, label i ≠ label j → A i j = 0) ∧
      ∀ δ : s → K, aeval (A - Matrix.diagonal (fun i => δ (label i)))
        (∏ a : s, (X - C ((a : K) - δ a)) ^ M.charpoly.roots.count (a : K)) = 0 := by
  classical
  let e := Matrix.toLinAlgEquiv' (R := K) (n := ι)
  let f : Module.End K (ι → K) := e M
  let s := M.charpoly.roots.toFinset
  let m (a : s) := M.charpoly.roots.count (a : K)
  let V (a : s) := f.genEigenspace (a : K) (m a)
  have hLarge : iSupIndep (fun a : s => f.maxGenEigenspace (a : K)) :=
    (Module.End.independent_maxGenEigenspace f).comp
      (f := fun a : s => (a : K)) Subtype.val_injective
  have hIndep : iSupIndep V :=
    hLarge.mono (fun a => (f.genEigenspace (a : K)).mono le_top)
  have hInt : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep
      (iSup_matrix_primary_eq_top M hSplit)
  let α (a : s) := Fin (Module.finrank K (V a))
  let v (a : s) : Basis (α a) K (V a) := Module.finBasis K (V a)
  let b₀ := hInt.collectedBasis v
  let std := Pi.basisFun K ι
  let t : (Σ a, α a) ≃ ι :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans
      (Module.finrank_eq_card_basis std))
  let b := b₀.reindex t
  let label (i : ι) := (t.symm i).1
  have hb (i : ι) : b i ∈ V (label i) := by
    change (b₀.reindex t) i ∈ V (label i)
    rw [Basis.reindex_apply]
    exact hInt.collectedBasis_mem v (t.symm i)
  have hRepr {x : ι → K} {a : s} (hx : x ∈ V a) (i : ι) (hi : label i ≠ a) :
      b.repr x i = 0 := by
    rw [show b.repr x i = b₀.repr x (t.symm i) from Basis.repr_reindex_apply _ _ _ _]
    exact hInt.collectedBasis_repr_of_mem_ne v hi.symm hx
  have hStable (a : s) {x : ι → K} (hx : x ∈ V a) : f x ∈ V a :=
    Module.End.mapsTo_genEigenspace_of_comm (Commute.refl f) (a : K) (m a) hx
  let U : (Matrix ι ι K)ˣ :=
    ⟨std.toMatrix b, b.toMatrix std,
      Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  let E := LinearMap.toMatrixAlgEquiv b
  have hA : (↑U⁻¹ : Matrix ι ι K) * M * (↑U : Matrix ι ι K) = E f := by
    change b.toMatrix std * M * std.toMatrix b = LinearMap.toMatrix b b f
    have hF : LinearMap.toMatrix std std f = M := by
      change LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) (Matrix.toLin' M) = M
      rw [← Matrix.toLin_eq_toLin', LinearMap.toMatrix_toLin]
    rw [← hF, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  refine ⟨U, label, ?_, ?_⟩
  · intro i j hij
    rw [hA, LinearMap.toMatrixAlgEquiv_apply]
    exact hRepr (hStable (label j) (hb j)) i hij
  · intro δ
    let D : Matrix ι ι K := Matrix.diagonal (fun i => δ (label i))
    let g : Module.End K (ι → K) := f - E.symm D
    have hG : E g = E f - D := by rw [map_sub, AlgEquiv.apply_symm_apply]
    have hD (a : s) {x : ι → K} (hx : x ∈ V a) : E.symm D x = δ a • x := by
      apply b.repr.injective
      ext i
      have h := congrFun (LinearMap.toMatrix_mulVec_repr b b (E.symm D) x) i
      change (E (E.symm D) *ᵥ (fun j => b.repr x j)) i = b.repr (E.symm D x) i at h
      rw [AlgEquiv.apply_symm_apply] at h
      simp only [D, Matrix.mulVec_diagonal] at h
      rw [← h, map_smul]
      by_cases hi : label i = a
      · simp [hi, smul_eq_mul]
      · simp [hRepr hx i hi]
    let q (a : s) : K[X] := (X - C ((a : K) - δ a)) ^ m a
    have hAlg : aeval g (∏ a : s, q a) = 0 := by
      apply b.ext
      intro i
      let a := label i
      let u := f - (a : K) • 1
      let w := g - ((a : K) - δ a) • 1
      have hu {x : ι → K} (hx : x ∈ V a) : u x ∈ V a := by
        change f x - (a : K) • x ∈ V a
        exact (V a).sub_mem (hStable a hx) ((V a).smul_mem _ hx)
      have hw {x : ι → K} (hx : x ∈ V a) : w x = u x := by
        change (f x - E.symm D x) - ((a : K) - δ a) • x = f x - (a : K) • x
        rw [hD a hx, sub_smul]
        abel
      have hpow (n : ℕ) {x : ι → K} (hx : x ∈ V a) : (w ^ n) x = (u ^ n) x := by
        induction n generalizing x with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hw hx]
          exact ih (hu hx)
      have hAnn : (u ^ m a) (b i) = 0 := Module.End.mem_genEigenspace_nat.mp (hb i)
      have hFactor : (aeval g (q a)) (b i) = 0 := by
        simp only [q, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
        rw [← sub_smul]
        exact (hpow (m a) (hb i)).trans hAnn
      obtain ⟨p, hp⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ a)
      rw [hp, mul_comm (q a) p, map_mul, Module.End.mul_apply, hFactor, map_zero]
      rfl
    rw [hA, ← hG]
    change aeval (E.toAlgHom g) (∏ a : s, q a) = 0
    rw [Polynomial.aeval_algHom_apply E.toAlgHom, hAlg, map_zero]

end EValuesFactorization
