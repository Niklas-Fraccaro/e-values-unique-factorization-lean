import RationalRamificationWeights
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finsupp.Basic

/-! A finite phase list embeds in a single exponent lattice with injective weight. -/

noncomputable section

namespace EValuesFactorization

variable {K γ : Type*} [Field K] [CharZero K] [Fintype γ]

/-- Choose one finite free exponent lattice for a finite set of actual
phase slopes. Rational dependencies among the slopes are retained. -/
theorem exists_injective_formalPhaseWeight (slope : γ → K) :
    ∃ (m : ℕ) (wt : (Fin m →₀ ℤ) →+ K) (phase : γ → (Fin m →₀ ℤ)),
      Function.Injective wt ∧ ∀ j, wt (phase j) = slope j := by
  classical
  let W := Submodule.span ℚ (Set.range slope)
  letI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range slope)
  let m := Module.finrank ℚ W
  let basis : Basis (Fin m) ℚ W := Module.finBasis ℚ W
  let v (j : γ) : W := ⟨slope j, Submodule.subset_span (Set.mem_range_self j)⟩
  obtain ⟨N, hN, s, hs⟩ := StrictEUnit.rational_weights_common_denominator
    (fun ij : γ × Fin m => (basis.repr (v ij.1)) ij.2)
  let toScaled : ℤ →+ ℚ :=
    { toFun := fun a => (a : ℚ) / (N : ℚ)
      map_zero' := by simp
      map_add' := fun a b => by rw [Int.cast_add, add_div] }
  let e := Finsupp.mapRange.addMonoidHom (α := Fin m) toScaled
  let g : (Fin m →₀ ℚ) →ₗ[ℚ] K := W.subtype.comp basis.repr.symm.toLinearMap
  let wt : (Fin m →₀ ℤ) →+ K := g.toAddMonoidHom.comp e
  let phase (j : γ) : Fin m →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun i => s (j, i))
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hE : Function.Injective e := by
    intro u v huv
    apply Finsupp.ext
    intro i
    have h := congrArg (fun x : Fin m →₀ ℚ => x i) huv
    change (u i : ℚ) / (N : ℚ) = (v i : ℚ) / (N : ℚ) at h
    exact_mod_cast (div_left_inj' hNQ).mp h
  have hG : Function.Injective g := Subtype.val_injective.comp basis.repr.symm.injective
  refine ⟨m, wt, phase, hG.comp hE, fun j => ?_⟩
  have hCoord : e (phase j) = basis.repr (v j) := by
    apply Finsupp.ext
    intro i
    exact hs (j, i)
  change ((basis.repr.symm (e (phase j)) : W) : K) = slope j
  rw [hCoord, LinearEquiv.symm_apply_apply]

end EValuesFactorization
