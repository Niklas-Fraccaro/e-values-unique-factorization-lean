import EValuesFactorization.AbsoluteRelativeRestriction
import EValuesFactorization.RelativeConjugationLieNormalizer

/-! The literal deck actions induce regular relative conjugations. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct Polynomial

variable {k G H : Type*} [Field k] [IsAlgClosed k]
  [CommRing G] [HopfAlgebra k G] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H]

local instance absoluteRamifiedDeckAbsolutePoints : Group (G →ₐ[k] k) := hopfPointGroup
local instance absoluteRamifiedDeckRelativePoints : Group (H →ₐ[k] k) := hopfPointGroup

set_option maxHeartbeats 1300000 in
/-- The literal deck point induces a regular conjugation with the
prescribed semidirect action on every relative point. Pullback reverses
the order of the deck steps. -/
theorem exists_absoluteDeckBialgConjugations {C : Type*} [Group C]
    (r : G →ₐc[k] H) (hr : Surjective r) (φ : C →* MulAut (H →ₐ[k] k))
    (F : ((H →ₐ[k] k) ⋊[φ] C) ≃* (G →ₐ[k] k))
    (hRel : ∀ p : H →ₐ[k] k, p.comp (r : G →ₐ[k] H) = F (SemidirectProduct.inl (φ := φ) p)) :
    ∃ B : C → (H →ₐc[k] H),
      (∀ c, let a := F (SemidirectProduct.inr (φ := φ) c)
        ((B c : H →ₐ[k] H).comp (r : G →ₐ[k] H)) =
          (tensorPoint ((Algebra.ofId k H).comp a) (r : G →ₐ[k] H)).comp
            (hopfConjugation k G)) ∧
      (∀ c (p : H →ₐ[k] k), p.comp (B c : H →ₐ[k] H) = (φ c) p) ∧
      B 1 = BialgHom.id k H ∧ ∀ c d, B (c * d) = (B d).comp (B c) := by
  classical
  let a (c : C) := F (SemidirectProduct.inr (φ := φ) c)
  have hConj (c : C) (p : H →ₐ[k] k) :
      (tensorPoint (a c) (p.comp (r : G →ₐ[k] H))).comp (hopfConjugation k G) =
        ((φ c) p).comp (r : G →ₐ[k] H) :=
    absoluteRelativeBialgRestriction_deckConjugation r φ F hRel c p
  choose B hB using fun c => exists_relativeConjugationBialgHom r hr (a c)
    (fun p => ⟨(φ c) p, hConj c p⟩)
  have hP (c : C) (p : H →ₐ[k] k) : p.comp (B c : H →ₐ[k] H) = (φ c) p := by
    have hTensor : p.comp (tensorPoint ((Algebra.ofId k H).comp (a c)) (r : G →ₐ[k] H)) =
        tensorPoint (a c) (p.comp (r : G →ₐ[k] H)) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [AlgHom.comp_apply, tensorPoint_tmul, Algebra.ofId_apply, map_mul, AlgHom.commutes]
      rfl
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hr x
    have h : (p.comp (B c : H →ₐ[k] H)).comp (r : G →ₐ[k] H) =
        ((φ c) p).comp (r : G →ₐ[k] H) := by
      calc
        _ = p.comp ((tensorPoint ((Algebra.ofId k H).comp (a c)) (r : G →ₐ[k] H)).comp
            (hopfConjugation k G)) := by rw [AlgHom.comp_assoc, hB c]
        _ = _ := by rw [← AlgHom.comp_assoc, hTensor, hConj]
    exact AlgHom.congr_fun h y
  have hExt {s t : H →ₐc[k] H}
      (h : ∀ p : H →ₐ[k] k, p.comp (s : H →ₐ[k] H) = p.comp (t : H →ₐ[k] H)) : s = t := by
    apply BialgHom.ext
    intro x
    by_contra hn
    obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr hn)
    apply hp
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun (h p) x
  refine ⟨B, hB, hP, hExt (fun p => ?_), fun c d => hExt (fun p => ?_)⟩
  · rw [hP, map_one]
    rfl
  · change p.comp (B (c * d) : H →ₐ[k] H) =
      p.comp ((B d : H →ₐ[k] H).comp (B c : H →ₐ[k] H))
    rw [← AlgHom.comp_assoc, hP, hP, hP, map_mul]
    rfl

end

end EValuesFactorization
