import EValuesFactorization.TripleHopfProduct
import Mathlib.RingTheory.Localization.Away.Basic

/-! Pull back a literal Cartan coordinate by the closed subgroup multiplication chart. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

variable {k H A B C : Type*} [Field k]
  [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C]

local notation "T" => (A ⊗[k] B) ⊗[k] C

set_option maxHeartbeats 1300000 in
/-- A Cartan coordinate on the actual Gauss chart is a fraction with a
power of the leading-minor equation as denominator. The numerator identity
holds for all points of the three-factor product over any coefficient algebra. -/
theorem exists_gaussCharacter_numerator_with_unit
    (πA : H →ₐc[k] A) (πB : H →ₐc[k] B) (πC : H →ₐc[k] C)
    (d : H) (e : Localization.Away d ≃ₐ[k] T)
    (he : ∀ a : H, e (algebraMap H (Localization.Away d) a) = tripleHopfProduct πA πB πC a)
    (χ : B) : ∃ (a : H) (m : ℕ),
      (IsUnit χ → IsUnit (algebraMap H (Localization.Away d) a)) ∧
      ∀ (K : Type*) [CommRing K] [Algebra k K] (l : A →ₐ[k] K) (t : B →ₐ[k] K) (r : C →ₐ[k] K),
        let p := hopfPointMul (l.comp (πA : H →ₐ[k] A)) (hopfPointMul (t.comp (πB : H →ₐ[k] B))
          (r.comp (πC : H →ₐ[k] C)))
        p a = t χ * p d ^ m := by
  let jA : A →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let jB : B →ₐ[k] T := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let jC : C →ₐ[k] T := Algebra.TensorProduct.includeRight
  let f := tripleHopfProduct πA πB πC
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers d) (e.symm (jB χ))
  obtain ⟨m, hm⟩ := s.prop
  have hTensor : f a = jB χ * f d ^ m := by
    have h' := (congrArg e h).symm
    rw [map_mul, e.apply_symm_apply, he, he] at h'
    have hEq : s.val = d ^ m := hm.symm
    rw [hEq, map_pow] at h'
    exact h'
  have hUnit (hc : IsUnit χ) : IsUnit (algebraMap H (Localization.Away d) a) := by
    rw [← h]
    exact ((hc.map jB).map e.symm).mul (IsLocalization.map_units (Localization.Away d) s)
  refine ⟨a, m, hUnit, fun K _ _ l t r => ?_⟩
  let ev : T →ₐ[k] K := tensorPoint (tensorPoint l t) r
  have hA : ev.comp jA = l := by
    apply AlgHom.ext
    intro x
    change tensorPoint (tensorPoint l t) r ((x ⊗ₜ[k] (1 : B)) ⊗ₜ[k] (1 : C)) = _
    simp only [tensorPoint_tmul, map_one, mul_one]
  have hB : ev.comp jB = t := by
    apply AlgHom.ext
    intro x
    change tensorPoint (tensorPoint l t) r (((1 : A) ⊗ₜ[k] x) ⊗ₜ[k] (1 : C)) = _
    simp only [tensorPoint_tmul, map_one, mul_one, one_mul]
  have hC : ev.comp jC = r := by
    apply AlgHom.ext
    intro x
    change tensorPoint (tensorPoint l t) r ((1 : A ⊗[k] B) ⊗ₜ[k] x) = _
    simp only [tensorPoint_tmul, map_one, one_mul]
  have hEv : ev.comp f = hopfPointMul (l.comp (πA : H →ₐ[k] A))
      (hopfPointMul (t.comp (πB : H →ₐ[k] B)) (r.comp (πC : H →ₐ[k] C))) := by
    letI : Group (H →ₐ[k] K) := hopfPointGroup
    change ev.comp (hopfPointListProduct
      [jA.comp (πA : H →ₐ[k] A), jB.comp (πB : H →ₐ[k] B), jC.comp (πC : H →ₐ[k] C)]) = _
    have hOne (p : H →ₐ[k] K) : hopfPointMul p hopfPointOne = p := mul_one p
    simp only [hopfPointListProduct_cons, hopfPointListProduct_nil, hopfPointMul_postcompose,
      hopfPointOne_postcompose, hOne, ← AlgHom.comp_assoc, hA, hB, hC]
  change (hopfPointMul (l.comp (πA : H →ₐ[k] A)) (hopfPointMul (t.comp (πB : H →ₐ[k] B))
    (r.comp (πC : H →ₐ[k] C)))) a = t χ *
      (hopfPointMul (l.comp (πA : H →ₐ[k] A)) (hopfPointMul (t.comp (πB : H →ₐ[k] B))
        (r.comp (πC : H →ₐ[k] C)))) d ^ m
  rw [← hEv, AlgHom.comp_apply, AlgHom.comp_apply, hTensor, map_mul, map_pow,
    ← AlgHom.comp_apply, hB]

/-- A Cartan coordinate on the actual Gauss chart is a fraction with a
power of the leading-minor equation as its denominator. -/
theorem exists_gaussCharacter_numerator
    (πA : H →ₐc[k] A) (πB : H →ₐc[k] B) (πC : H →ₐc[k] C)
    (d : H) (e : Localization.Away d ≃ₐ[k] T)
    (he : ∀ a : H, e (algebraMap H (Localization.Away d) a) = tripleHopfProduct πA πB πC a)
    (χ : B) : ∃ (a : H) (m : ℕ),
      ∀ (K : Type*) [CommRing K] [Algebra k K] (l : A →ₐ[k] K) (t : B →ₐ[k] K) (r : C →ₐ[k] K),
        let p := hopfPointMul (l.comp (πA : H →ₐ[k] A)) (hopfPointMul (t.comp (πB : H →ₐ[k] B))
          (r.comp (πC : H →ₐ[k] C)))
        p a = t χ * p d ^ m := by
  obtain ⟨a, m, _, h⟩ := exists_gaussCharacter_numerator_with_unit πA πB πC d e he χ
  exact ⟨a, m, h⟩

end

end EValuesFactorization
