import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Scalar centralizers for prescribed irreducible representations. -/

noncomputable section

namespace EValuesFactorization

variable {k V ι : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Nontrivial V]

/-- Commutation with an irreducible family forces a finite-dimensional
endomorphism to act by a scalar. -/
theorem eq_scalar_of_commute_irreducibleFamily
    (ρ : ι → Module.End k V)
    (hIrreducible : ∀ W : Submodule k V, (∀ i x, x ∈ W → ρ i x ∈ W) → W = ⊥ ∨ W = ⊤)
    (F : Module.End k V) (hF : ∀ i, Commute F (ρ i)) : ∃ a : k, F = a • 1 := by
  obtain ⟨a, ha⟩ := F.exists_eigenvalue
  let W := F.eigenspace a
  have hW (i : ι) (x : V) (hx : x ∈ W) : ρ i x ∈ W := by
    have h := congrArg (fun e : Module.End k V => e x) (hF i).eq
    change F (ρ i x) = ρ i (F x) at h
    apply Module.End.mem_eigenspace_iff.mpr
    rw [h, Module.End.mem_eigenspace_iff.mp hx, map_smul]
  have hTop := (hIrreducible W hW).resolve_left (Module.End.hasEigenvalue_iff.mp ha)
  refine ⟨a, LinearMap.ext fun x => ?_⟩
  have hx : x ∈ W := by rw [hTop]; exact Submodule.mem_top
  exact Module.End.mem_eigenspace_iff.mp hx

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The matrix centralizer of the irreducible family is the scalar line. -/
theorem eq_scalar_of_commute_irreducibleMatrixFamily
    (ρ : ι → Matrix n n k)
    (hIrreducible : ∀ W : Submodule k (n → k),
      (∀ i x, x ∈ W → (ρ i).mulVecLin x ∈ W) → W = ⊥ ∨ W = ⊤)
    (F : Matrix n n k) (hF : ∀ i, Commute F (ρ i)) : ∃ a : k, F = a • 1 := by
  let T : Matrix n n k ≃ₐ[k] Module.End k (n → k) := Matrix.toLinAlgEquiv'
  have hT (M : Matrix n n k) : T M = M.mulVecLin := rfl
  obtain ⟨a, ha⟩ := eq_scalar_of_commute_irreducibleFamily (fun i => (ρ i).mulVecLin)
    hIrreducible F.mulVecLin (fun i => by simpa only [hT] using (hF i).map T)
  refine ⟨a, T.injective ?_⟩
  rw [hT, map_smul, map_one]
  exact ha

/-- In the determinant-one group the same centralizer consists of scalar
matrices of order dividing the representation dimension. -/
theorem eq_scalar_root_of_commute_irreducibleMatrixFamily
    (ρ : ι → Matrix n n k)
    (hIrreducible : ∀ W : Submodule k (n → k),
      (∀ i x, x ∈ W → (ρ i).mulVecLin x ∈ W) → W = ⊥ ∨ W = ⊤)
    (F : Matrix n n k) (hF : ∀ i, Commute F (ρ i)) (hDet : F.det = 1) :
    ∃ a : k, a ^ Fintype.card n = 1 ∧ F = a • 1 := by
  obtain ⟨a, hEq⟩ := eq_scalar_of_commute_irreducibleMatrixFamily ρ hIrreducible F hF
  refine ⟨a, ?_, hEq⟩
  rwa [hEq, Matrix.det_smul, Matrix.det_one, mul_one] at hDet

end EValuesFactorization
