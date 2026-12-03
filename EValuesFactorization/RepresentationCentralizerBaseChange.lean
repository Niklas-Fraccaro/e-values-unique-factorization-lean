import EValuesFactorization.IrreducibleRepresentationCentralizer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The scalar centralizer of an irreducible representation persists on algebra-valued points. -/

noncomputable section

open scoped Matrix

namespace EValuesFactorization

private theorem injective_mulVecLin_map {k A m n : Type*} [Field k] [CommRing A] [Algebra k A]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n k) (hM : Function.Injective M.mulVecLin) :
    Function.Injective (M.map (algebraMap k A)).mulVecLin := by
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hM)
  let N := LinearMap.toMatrix' g
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact hg
  have hMap : N.map (algebraMap k A) * M.map (algebraMap k A) = 1 := by
    let ψ : Matrix n n k →+* Matrix n n A := (algebraMap k A).mapMatrix
    rw [← Matrix.map_mul (f := algebraMap k A), hNM]
    exact map_one ψ
  intro x y h
  have h' := congrArg (N.map (algebraMap k A)).mulVec h
  change (N.map (algebraMap k A)) *ᵥ ((M.map (algebraMap k A)) *ᵥ x) =
    (N.map (algebraMap k A)) *ᵥ ((M.map (algebraMap k A)) *ᵥ y) at h'
  simpa only [Matrix.mulVec_mulVec, hMap, Matrix.one_mulVec] using h'

section System

variable {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private def centralizerSystem (ρ : ι → Matrix n n R) (o : n) : Matrix (Option (ι × n × n)) (n × n) R
  | none, q => if q = (o, o) then 1 else 0
  | some (i, j, l), q => (if j = q.1 then ρ i q.2 l else 0) - (if l = q.2 then ρ i j q.1 else 0)

private theorem centralizerSystem_none (ρ : ι → Matrix n n R) (o : n) (F : Matrix n n R) :
    (centralizerSystem ρ o *ᵥ fun q => F q.1 q.2) none = F o o := by
  classical
  simp [centralizerSystem, Matrix.mulVec, dotProduct]

private theorem centralizerSystem_some (ρ : ι → Matrix n n R) (o : n) (F : Matrix n n R) (i : ι) (j l : n) :
    (centralizerSystem ρ o *ᵥ fun q => F q.1 q.2) (some (i, j, l)) =
      (F * ρ i - ρ i * F) j l := by
  simp only [Matrix.mulVec, dotProduct, centralizerSystem, sub_mul, Finset.sum_sub_distrib,
    Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  congr 1
  · simp [eq_comm, mul_comm]
  · simp [eq_comm]

end System

variable {k A n ι : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [DecidableEq ι]

/-- Commuting with an algebraically irreducible family after any commutative
base change forces a matrix to lie on the scalar line over that algebra. -/
theorem eq_scalar_of_commute_baseChange_irreducibleMatrixFamily
    (ρ : ι → Matrix n n k)
    (hIrreducible : ∀ W : Submodule k (n → k),
      (∀ i x, x ∈ W → (ρ i).mulVecLin x ∈ W) → W = ⊥ ∨ W = ⊤)
    (F : Matrix n n A) (hF : ∀ i, Commute F ((ρ i).map (algebraMap k A))) : ∃ a : A, F = a • 1 := by
  classical
  let o : n := Classical.choice inferInstance
  let M := centralizerSystem ρ o
  have hM : Function.Injective M.mulVecLin := by
    intro x y h
    let X : Matrix n n k := fun i j => x (i, j)
    let Y : Matrix n n k := fun i j => y (i, j)
    have hXY₀ : X o o = Y o o := by
      have h' := congrFun h none
      change (M *ᵥ fun q => X q.1 q.2) none = (M *ᵥ fun q => Y q.1 q.2) none at h'
      rw [centralizerSystem_none, centralizerSystem_none] at h'
      exact h'
    have hComm (i : ι) : Commute (X - Y) (ρ i) := by
      change (X - Y) * ρ i = ρ i * (X - Y)
      ext j l : 1
      have h' := congrFun h (some (i, j, l))
      change (M *ᵥ fun q => X q.1 q.2) (some (i, j, l)) = (M *ᵥ fun q => Y q.1 q.2) (some (i, j, l)) at h'
      rw [centralizerSystem_some, centralizerSystem_some, Matrix.sub_apply, Matrix.sub_apply] at h'
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply]
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp h'
    obtain ⟨a, ha⟩ := eq_scalar_of_commute_irreducibleMatrixFamily ρ hIrreducible (X - Y) hComm
    have ha₀ : a = 0 := by
      have h := congrArg (fun B : Matrix n n k => B o o) ha
      simpa only [Matrix.sub_apply, hXY₀, sub_self, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] using h.symm
    have hXY : X = Y := sub_eq_zero.mp (by simpa only [ha₀, zero_smul] using ha)
    funext q
    exact congrArg (fun B : Matrix n n k => B q.1 q.2) hXY
  let φ := algebraMap k A
  let ρA (i : ι) := (ρ i).map φ
  have hMap : M.map φ = centralizerSystem ρA o := by
    ext t q : 1
    cases t with
    | none => simp [M, centralizerSystem, apply_ite φ]
    | some t => rcases t with ⟨i, j, l⟩; simp [M, centralizerSystem, ρA, apply_ite φ]
  have hInject : Function.Injective (centralizerSystem ρA o).mulVecLin := by
    rw [← hMap]
    exact injective_mulVecLin_map M hM
  let a := F o o
  refine ⟨a, ?_⟩
  have hEq : (fun q : n × n => F q.1 q.2) = fun q => (a • (1 : Matrix n n A)) q.1 q.2 := by
    apply hInject
    funext t
    change (centralizerSystem ρA o *ᵥ fun q => F q.1 q.2) t =
      (centralizerSystem ρA o *ᵥ fun q => (a • (1 : Matrix n n A)) q.1 q.2) t
    cases t with
    | none => rw [centralizerSystem_none, centralizerSystem_none, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    | some t =>
      rcases t with ⟨i, j, l⟩
      rw [centralizerSystem_some, centralizerSystem_some, (hF i).eq, sub_self, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_self]
  ext i j : 1
  exact congrFun hEq (i, j)

/-- The determinant-one kernel is the scalar group of roots of unity on
every algebra-valued point, including nonreduced base algebras. -/
theorem eq_scalar_root_of_commute_baseChange_irreducibleMatrixFamily
    (ρ : ι → Matrix n n k)
    (hIrreducible : ∀ W : Submodule k (n → k),
      (∀ i x, x ∈ W → (ρ i).mulVecLin x ∈ W) → W = ⊥ ∨ W = ⊤)
    (F : Matrix n n A) (hF : ∀ i, Commute F ((ρ i).map (algebraMap k A))) (hDet : F.det = 1) :
    ∃ a : A, a ^ Fintype.card n = 1 ∧ F = a • 1 := by
  obtain ⟨a, ha⟩ := eq_scalar_of_commute_baseChange_irreducibleMatrixFamily ρ hIrreducible F hF
  refine ⟨a, ?_, ha⟩
  rwa [ha, Matrix.det_smul, Matrix.det_one, mul_one] at hDet

end EValuesFactorization
