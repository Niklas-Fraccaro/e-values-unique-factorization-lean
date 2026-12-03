import EValuesFactorization.PerfectLieAdjointNilpotence
import WideE.AdjointExponential
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A nilpotent matrix normalizer of the faithfully represented Killing
Lie algebra has an inner action given by a nilpotent element of that algebra. -/

noncomputable section

open LieAlgebra WideE
open scoped Matrix

namespace EValuesFactorization

variable {k L ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [Fintype ι] [DecidableEq ι]

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k L] [Fintype ι] [DecidableEq ι] in
/-- A semisimple Lie algebra equals its first derived ideal. -/
theorem derivedSeries_eq_top_of_semisimple [IsSemisimple k L] :
    derivedSeries k L 1 = ⊤ := by
  apply top_unique
  rw [← IsSemisimple.sSup_atoms_eq_top (R := k) (L := L)]
  apply sSup_le
  intro I hI
  have hAtom : IsAtom I := hI
  have hBracket : ⁅I, I⁆ = I := (hAtom.le_iff_eq fun h =>
    IsSemisimple.non_abelian_of_isAtom I hAtom ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot I).mpr h)).mp
      (LieSubmodule.lie_le_left I I)
  change I ≤ ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆
  rw [← hBracket]
  exact LieSubmodule.mono_lie le_top le_top

omit [FiniteDimensional k L] in
/-- The matrix of an adjoint-nilpotent element of a perfect Lie algebra
is nilpotent in the chosen representation. -/
theorem isNilpotent_matrix_of_isNilpotent_ad
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hPerfect : derivedSeries k L 1 = ⊤)
    (x : L) (hx : IsNilpotent (LieAlgebra.ad k L x)) : IsNilpotent (ρ x) := by
  let E : Matrix ι ι k ≃ₐ[k] Module.End k (ι → k) := Matrix.toLinAlgEquiv'
  let ρ' := E.toLieEquiv.toLieHom.comp ρ
  letI : LieRingModule L (ι → k) := LieRingModule.compLieHom (ι → k) ρ'
  letI : LieModule k L (ι → k) := LieModule.compLieHom (ι → k) ρ'
  have hEnd : IsNilpotent (E (ρ x)) :=
    isNilpotent_toEnd_of_perfect_of_isNilpotent_ad (V := ι → k) hPerfect x hx
  simpa only [AlgEquiv.symm_apply_apply] using hEnd.map E.symm

set_option maxHeartbeats 1500000 in
/-- The commutator with a nilpotent matrix which preserves a faithful
finite-dimensional Killing Lie algebra is inner, with a nilpotent
matrix in the same faithful representation. -/
theorem exists_nilpotent_innerMatrix_of_normalizer [IsKilling k L]
    (ρ : L →ₗ⁅k⁆ Matrix ι ι k) (hρ : Function.Injective ρ)
    (N : Matrix ι ι k) (hN : IsNilpotent N)
    (hNorm : ∀ y : L, ⁅N, ρ y⁆ ∈ Set.range ρ) :
    ∃ x : L, IsNilpotent (ρ x) ∧ ∀ y : L, ⁅N, ρ y⁆ = ⁅ρ x, ρ y⁆ := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective ρ.toLinearMap (LinearMap.ker_eq_bot.mpr hρ)
  let d : L →ₗ[k] L := r.comp ((LieAlgebra.ad k (Matrix ι ι k) N).comp ρ.toLinearMap)
  have hd (y : L) : ρ (d y) = ⁅N, ρ y⁆ := by
    change ρ (r ⁅N, ρ y⁆) = _
    obtain ⟨z, hz⟩ := hNorm y
    rw [← hz]
    exact congrArg ρ (DFunLike.congr_fun hr z)
  let D : LieDerivation k L L :=
    { toLinearMap := d
      leibniz' := fun y z => by
        apply hρ
        rw [hd, LieHom.map_sub, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, hd, hd,
          leibniz_lie, ← lie_skew (ρ z), sub_neg_eq_add, add_comm] }
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  have hDx (y : L) : ⁅x, y⁆ = d y := by
    rw [← LieAlgebra.ad_apply k L x y, ← LieDerivation.coe_ad_apply_eq_ad_apply x]
    exact LieDerivation.congr_fun hx y
  have hComm (y : L) : ⁅N, ρ y⁆ = ⁅ρ x, ρ y⁆ := by
    rw [← LieHom.map_lie, hDx, hd]
  have hNil : IsNilpotent (LieAlgebra.ad k L x) := by
    obtain ⟨n, hn⟩ := isNilpotent_leftAdjointDerivation_of_isNilpotent (k := k) N hN
    let M := (leftAdjointDerivation k N).toLinearMap
    have hInter : M.comp ρ.toLinearMap = ρ.toLinearMap.comp (LieAlgebra.ad k L x) := by
      apply LinearMap.ext
      intro y
      change leftAdjointDerivation k N (ρ y) = ρ (LieAlgebra.ad k L x y)
      rw [leftAdjointDerivation_apply, LieAlgebra.ad_apply]
      exact (hComm y).trans (LieHom.map_lie ρ x y).symm
    have hPower := Module.End.commute_pow_left_of_commute hInter n
    refine ⟨n, LinearMap.ext fun y => hρ ?_⟩
    have hAt := DFunLike.congr_fun hPower y
    change (M ^ n) (ρ y) = ρ (((LieAlgebra.ad k L x) ^ n) y) at hAt
    rw [show M ^ n = 0 from hn, LinearMap.zero_apply] at hAt
    exact hAt.symm.trans (map_zero ρ.toLinearMap).symm
  have hMatrix := isNilpotent_matrix_of_isNilpotent_ad ρ derivedSeries_eq_top_of_semisimple x hNil
  exact ⟨x, hMatrix, hComm⟩

end EValuesFactorization
