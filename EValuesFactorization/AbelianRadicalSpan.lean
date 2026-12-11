import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Radicals span a finite abelian Galois extension that contains algebraically closed constants. -/

namespace EValuesFactorization

open Polynomial

set_option maxHeartbeats 1500000 in
/-- Over algebraically closed constants of characteristic zero, the elements
whose group-order power belongs to the base span a finite abelian Galois extension. -/
theorem span_radicals_of_commutative_galois
    {k F L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hComm : ∀ σ τ : L ≃ₐ[F] L, Commute σ τ) :
    Submodule.span k {x : L | x ^ Nat.card (L ≃ₐ[F] L) ∈ (⊥ : IntermediateField F L)} = ⊤ := by
  classical
  let G := L ≃ₐ[F] L
  letI : Fintype G := AlgEquiv.fintype F L
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  let S := Submodule.span k {x : L | x ^ n ∈ (⊥ : IntermediateField F L)}
  apply top_unique
  intro x _
  let W := Submodule.span k (Set.range fun σ : G => σ x)
  letI : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  let f (σ : G) : L →ₗ[k] L := (σ.restrictScalars k).toLinearMap
  have hW (σ : G) : ∀ y ∈ W, f σ y ∈ W := by
    intro y hy
    have h : W.map (f σ) ≤ W := by
      dsimp only [W]
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨σ * τ, rfl⟩
    exact h (Submodule.mem_map_of_mem hy)
  let ρ : G →* Module.End k W :=
    { toFun := fun σ => (f σ).restrict (hW σ)
      map_one' := LinearMap.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl }
  have hPow (σ : G) : ρ σ ^ n = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  have hSemisimple (σ : G) : (ρ σ).IsFinitelySemisimple :=
    (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : k) (by exact_mod_cast hn.ne') one_ne_zero).squarefree (by
        simp only [map_sub, map_pow, aeval_X, aeval_C, map_one, hPow, sub_self])).isFinitelySemisimple
  have hSpan := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    ρ (fun σ τ _ => (hComm σ τ).map ρ) (fun σ => (ρ σ).iSup_maxGenEigenspace_eq_top)
  simp_rw [fun σ => (hSemisimple σ).maxGenEigenspace_eq_eigenspace] at hSpan
  have hFix : IntermediateField.fixedField (⊤ : Subgroup G) = ⊥ :=
    ((IsGalois.tfae (F := F) (E := L)).out 0 1).mp (inferInstance : IsGalois F L)
  have hLe : (⨆ χ : G → k, ⨅ σ, (ρ σ).eigenspace (χ σ)) ≤ S.comap W.subtype := by
    apply iSup_le
    intro χ y hy
    change (y : L) ∈ S
    apply Submodule.subset_span
    change (y : L) ^ n ∈ (⊥ : IntermediateField F L)
    rw [← hFix]
    intro σ
    have hEig : ρ σ.val y = χ σ.val • y :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hy σ.val)
    have hEigPow (j : ℕ) : (ρ σ.val ^ j) y = χ σ.val ^ j • y := by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, hEig, smul_smul, pow_succ]
    by_cases hz : (y : L) = 0
    · simp [hz]
    have hS : algebraMap k L (χ σ.val ^ n) = 1 := by
      have he := congrArg Subtype.val (hEigPow n)
      rw [hPow] at he
      change (y : L) = (χ σ.val ^ n) • (y : L) at he
      rw [Algebra.smul_def] at he
      exact (mul_right_cancel₀ hz ((one_mul (y : L)).trans he)).symm
    have he : σ.val (y : L) = algebraMap k L (χ σ.val) * (y : L) := by
      have h := congrArg Subtype.val hEig
      change σ.val (y : L) = χ σ.val • (y : L) at h
      exact h.trans (Algebra.smul_def _ _)
    change σ.val ((y : L) ^ n) = (y : L) ^ n
    rw [map_pow, he, mul_pow, ← map_pow, hS, one_mul]
  rw [hSpan] at hLe
  let y : W := ⟨x, Submodule.subset_span ⟨1, rfl⟩⟩
  exact hLe (show y ∈ (⊤ : Submodule k W) from Submodule.mem_top)

end EValuesFactorization
