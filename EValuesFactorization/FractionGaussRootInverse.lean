import EValuesFactorization.ExtendedBigCellFractionUniqueness
import EValuesFactorization.PrincipalChartTranslations
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.FieldSimp

/-! Opposite simple-root updates define inverse translations of the covered function field. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Under the Gauss update, the denominator for the opposite update is
the inverse of the first denominator. Their factors on a torus character cancel. -/
theorem gaussFractionMaps_cancel_torusValue (f g : K →ₐ[k] K) (a : k) (b t : K) (n : ℤ)
    (hv : 1 + algebraMap k K a * b ≠ 0)
    (hfb : f b = b / (1 + algebraMap k K a * b))
    (hf : f t = (1 + algebraMap k K a * b) ^ n * t)
    (hg : g t = (1 + algebraMap k K (-a) * b) ^ n * t) : f (g t) = t := by
  have h : f (1 + algebraMap k K (-a) * b) = (1 + algebraMap k K a * b)⁻¹ := by
    rw [map_add, map_one, map_mul, AlgHom.commutes, hfb, map_neg]
    field_simp [hv]
  rw [hg, map_mul, map_zpow₀, h, hf, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hv, one_zpow, one_mul]

variable {H A B C W : Type*} [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [AddCommGroup W]

local notation "S" => ((A ⊗[k] AddMonoidAlgebra k W) ⊗[k] C)
local notation "T" => ((A ⊗[k] B) ⊗[k] C)

set_option maxHeartbeats 850000 in
/-- The two Gauss lifts for opposite parameters are inverse on the
covering field. Knowing the lower translation and the simple coordinate
and character formulas suffices to check this. -/
theorem exists_fractionGaussRootTranslationEquiv [IsDomain S] [Algebra S K]
    [IsScalarTower k S K] [IsFractionRing S K]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] AddMonoidAlgebra k W) {d : H} (chart : Localization.Away d ≃ₐ[k] T)
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    (p : H →ₐ[k] k) (a : k) (b : K) (ν : W →+ ℤ) (f g : K →ₐ[k] K) :
    let j := IsScalarTower.toAlgHom k S K
    let m : AddMonoidAlgebra k W →ₐ[k] S := Algebra.TensorProduct.includeLeft.comp
      Algebra.TensorProduct.includeRight
    let P := (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)).comp
      (tripleHopfProduct πL πD πU)
    let j₀ := j.comp P
    let t (w : W) := j (m (AddMonoidAlgebra.single w 1))
    (f.comp j₀ = j₀.comp (hopfTranslation p).toAlgHom) →
    (g.comp j₀ = j₀.comp (hopfTranslation p).symm.toAlgHom) →
    (∀ e : k, e = a ∨ e = -a → 1 + algebraMap k K e * b ≠ 0) →
    f b = b / (1 + algebraMap k K a * b) → g b = b / (1 + algebraMap k K (-a) * b) →
    (∀ w, f (t w) = (1 + algebraMap k K a * b) ^ (ν w) * t w) →
    (∀ w, g (t w) = (1 + algebraMap k K (-a) * b) ^ (ν w) * t w) →
    ∃ e : K ≃ₐ[k] K, e.toAlgHom = f ∧ e.symm.toAlgHom = g := by
  intro j m P j₀ t hF hG hv hfb hgb hf hg
  have hfg : f.comp g = AlgHom.id k K := by
    apply fractionMap_eq_of_extendedBigCell πL πD πU i chart hChart
    · change (f.comp g).comp j₀ = (AlgHom.id k K).comp j₀
      rw [AlgHom.comp_assoc, hG, ← AlgHom.comp_assoc, hF, AlgHom.id_comp, AlgHom.comp_assoc]
      apply AlgHom.ext
      intro x
      change j₀ (hopfTranslation p ((hopfTranslation p).symm x)) = j₀ x
      rw [AlgEquiv.apply_symm_apply]
    · apply AddMonoidAlgebra.algHom_ext
      intro w
      change f (g (t w)) = t w
      exact gaussFractionMaps_cancel_torusValue f g a b (t w) (ν w) (hv a (Or.inl rfl)) hfb (hf w) (hg w)
  have hgf : g.comp f = AlgHom.id k K := by
    apply fractionMap_eq_of_extendedBigCell πL πD πU i chart hChart
    · change (g.comp f).comp j₀ = (AlgHom.id k K).comp j₀
      rw [AlgHom.comp_assoc, hF, ← AlgHom.comp_assoc, hG, AlgHom.id_comp, AlgHom.comp_assoc]
      apply AlgHom.ext
      intro x
      change j₀ ((hopfTranslation p).symm (hopfTranslation p x)) = j₀ x
      rw [AlgEquiv.symm_apply_apply]
    · apply AddMonoidAlgebra.algHom_ext
      intro w
      change g (f (t w)) = t w
      refine gaussFractionMaps_cancel_torusValue g f (-a) b (t w) (ν w)
        (hv (-a) (Or.inr rfl)) hgb (hg w) ?_
      simpa only [neg_neg] using hf w
  let e : K ≃ₐ[k] K :=
    { f with
      invFun := g
      left_inv := AlgHom.congr_fun hgf
      right_inv := AlgHom.congr_fun hfg }
  exact ⟨e, rfl, AlgHom.ext fun _ => rfl⟩

end EValuesFactorization
