import EValuesFactorization.AbsoluteDeckPointAction
import EValuesFactorization.AbsoluteDeckFaithfulMatrix
import EValuesFactorization.HopfMapFromPoints
import Mathlib.GroupTheory.SemidirectProduct
import WideE.HopfAdjoint

/-! The identity deck branch is the marked relative Hopf subgroup. -/

noncomputable section

open WideE
open scoped Polynomial

namespace EValuesFactorization

variable {k G H ι C : Type*} [Field k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H]
  [Fintype ι] [DecidableEq ι] [Group C]

local instance absoluteRelativeRestrictionAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance absoluteRelativeRestrictionConnectedPoints : Group (H →ₐ[k] k) := hopfPointGroup

omit [IsAlgClosed k] [Fintype ι] [DecidableEq ι] in
theorem absoluteDeckRelativeRestriction_comp_point
    (chart : (ι → H[X]) ≃ₐ[k] G) (i₀ : ι) (p : H →ₐ[k] k) :
    p.comp (absoluteDeckRelativeRestriction chart i₀) = (polynomialDeckPoint i₀ 0 p).comp chart.symm.toAlgHom := by
  apply AlgHom.ext
  intro a
  let b := chart.symm a i₀
  change p.toRingHom (b.eval 0) = b.eval₂ p.toRingHom 0
  have h := (Polynomial.eval₂_hom (p := b) p.toRingHom (0 : H)).symm
  rw [map_zero] at h
  exact h

set_option maxHeartbeats 850000 in
/-- The marked restriction is a surjective bialgebra map with exactly the
coordinate map obtained by evaluating the identity branch at zero. -/
theorem exists_absoluteRelativeBialgRestriction [IsDomain H] [Algebra.FiniteType k H]
    (chart : (ι → H[X]) ≃ₐ[k] G) (i₀ : ι) (φ : C →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] C) ≃* (G →ₐ[k] k))
    (hF : ∀ p, F ⟨p, 1⟩ = (polynomialDeckPoint i₀ 0 p).comp chart.symm.toAlgHom) :
    ∃ f : G →ₐc[k] H,
      (f : G →ₐ[k] H) = absoluteDeckRelativeRestriction chart i₀ ∧ Function.Surjective f := by
  let f := absoluteDeckRelativeRestriction chart i₀
  let l := F.toMonoidHom.comp (SemidirectProduct.inl (φ := φ))
  have hl (p : H →ₐ[k] k) : p.comp f = l p := by
    change p.comp f = F ⟨p, 1⟩
    exact (absoluteDeckRelativeRestriction_comp_point chart i₀ p).trans (hF p).symm
  have hε : (Bialgebra.counitAlgHom k H).comp f = Bialgebra.counitAlgHom k G :=
    (hl 1).trans (map_one l)
  have hMul (p q : H →ₐ[k] k) : (hopfPointMul p q).comp f = hopfPointMul (p.comp f) (q.comp f) := by
    change (p * q).comp f = p.comp f * q.comp f
    rw [hl, hl, hl, map_mul]
  let g := bialgHom_of_groupPoints f hε hMul
  exact ⟨g, rfl, absoluteDeckRelativeRestriction_surjective chart i₀⟩

/-- The literal absolute deck point conjugates the relative subgroup by
the corresponding semidirect action on relative points. -/
theorem absoluteRelativeBialgRestriction_deckConjugation
    (r : G →ₐc[k] H) (φ : C →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] C) ≃* (G →ₐ[k] k))
    (hRel : ∀ p : H →ₐ[k] k, p.comp (r : G →ₐ[k] H) = F (SemidirectProduct.inl (φ := φ) p))
    (c : C) (p : H →ₐ[k] k) :
    (tensorPoint (F (SemidirectProduct.inr (φ := φ) c)) (p.comp (r : G →ₐ[k] H))).comp
      (hopfConjugation k G) = ((φ c) p).comp (r : G →ₐ[k] H) := by
  rw [hopfConjugation_eval, hRel, hRel, ← map_inv, ← map_mul, ← map_mul,
    ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut]

end EValuesFactorization
