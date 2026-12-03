import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.Solvable
import Mathlib.RingTheory.Finiteness.Nilpotent

/-! Adjoint nilpotence in a perfect Lie algebra is nilpotence in every finite
dimensional representation. -/

noncomputable section

open LieAlgebra LieModule

namespace EValuesFactorization

variable {k L V : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [AddCommGroup V] [Module k V]
  [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V]

set_option maxHeartbeats 800000 in
/-- The generalized eigenspaces of an adjoint-nilpotent element are stable
under the whole Lie algebra. Perfectness makes its trace zero on each,
forcing every occurring eigenvalue to vanish in characteristic zero. -/
theorem isNilpotent_toEnd_of_perfect_of_isNilpotent_ad
    (hPerfect : derivedSeries k L 1 = ⊤) (x : L) (hx : IsNilpotent (LieAlgebra.ad k L x)) :
    IsNilpotent (LieModule.toEnd k L V x) := by
  let F := LieModule.toEnd k L V x
  have hZeroWeight (y : L) : y ∈ (LieModule.toEnd k L L x).maxGenEigenspace 0 := by
    obtain ⟨n, hn⟩ := hx
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
    exact ⟨n, by rw [show (LieModule.toEnd k L L x) ^ n = 0 from hn, LinearMap.zero_apply]⟩
  have hNo (μ : k) (hμ : μ ≠ 0) : F.maxGenEigenspace μ = ⊥ := by
    by_contra hE
    let U : LieSubmodule k L V :=
      { toSubmodule := F.maxGenEigenspace μ
        lie_mem := by
          intro y v hv
          simpa only [zero_add] using lie_mem_maxGenEigenspace_toEnd (hZeroWeight y) hv }
    letI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hE
    let f := LieModule.toEnd k L U x
    let T := f - μ • (1 : Module.End k U)
    have hPow (n : ℕ) (u : U) : ((T ^ n) u).val = ((F - μ • 1) ^ n) u.val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change F (((T ^ n) u).val) - μ • ((T ^ n) u).val =
          F (((F - μ • 1) ^ n) u.val) - μ • ((F - μ • 1) ^ n) u.val
        rw [ih]
    have hT : IsNilpotent T := by
      rw [Module.End.isNilpotent_iff_of_finite]
      intro u
      have hu : u.val ∈ F.maxGenEigenspace μ := u.property
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace F μ u.val).mp hu
      exact ⟨n, Subtype.ext ((hPow n u).trans hn)⟩
    let Tr : L →ₗ[k] k := (LinearMap.trace k U).comp (LieModule.toEnd k L U).toLinearMap
    have hBracket (y z : L) : Tr ⁅y, z⁆ = 0 := by
      change LinearMap.trace k U (LieModule.toEnd k L U ⁅y, z⁆) = 0
      rw [LieHom.map_lie, LinearMap.trace_lie]
    let I : LieIdeal k L :=
      { toSubmodule := LinearMap.ker Tr
        lie_mem := fun {y z} _ => LinearMap.mem_ker.mpr (hBracket y z) }
    have hPerfectI : (⊤ : LieIdeal k L) ≤ I := by
      rw [← hPerfect]
      change ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ ≤ I
      exact (LieSubmodule.lie_le_iff _ _ _).mpr fun y _ z _ => LinearMap.mem_ker.mpr (hBracket y z)
    have hTr : LinearMap.trace k U f = 0 :=
      LinearMap.mem_ker.mp (hPerfectI (show x ∈ (⊤ : LieIdeal k L) from LieSubmodule.mem_top x))
    have hTrace := (LinearMap.isNilpotent_trace_of_isNilpotent hT).eq_zero
    change LinearMap.trace k U (f - μ • (1 : Module.End k U)) = 0 at hTrace
    rw [map_sub, map_smul, hTr, Module.End.one_eq_id, LinearMap.trace_id,
      zero_sub, neg_eq_zero, smul_eq_mul] at hTrace
    exact (mul_ne_zero hμ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Module.finrank_pos (R := k) (M := U))))) hTrace
  have hAll : F.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top F]
    apply iSup_le
    intro μ
    by_cases hμ : μ = 0
    · rw [hμ]
    · rw [hNo μ hμ]
      exact bot_le
  change IsNilpotent F
  rw [Module.End.isNilpotent_iff_of_finite]
  intro v
  have hv : v ∈ F.maxGenEigenspace 0 := by rw [hAll]; trivial
  simpa only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] using hv

end EValuesFactorization
