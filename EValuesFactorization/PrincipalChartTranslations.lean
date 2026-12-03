import EValuesFactorization.IntegralPrincipalChartFractionMap
import EValuesFactorization.BigCellTranslationCover
import WideE.HopfPointGroup

/-! Dominant chart translations and the subgroup that lifts to the covering field. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Field K] [Algebra k K]

/-- Evaluating a translated function is multiplication by the translating point. -/
theorem eval_hopfTranslation {J : Type*} [CommRing J] [Algebra k J] (p : H →ₐ[k] k) (q : H →ₐ[k] J) :
    q.comp (hopfTranslation p).toAlgHom = hopfPointMul ((Algebra.ofId k J).comp p) q := by
  apply AlgHom.ext
  intro a
  change q ((Algebra.TensorProduct.lid k H) (Algebra.TensorProduct.map p (AlgHom.id k H)
    (Bialgebra.comulAlgHom k H a))) = tensorPoint ((Algebra.ofId k J).comp p) q (Bialgebra.comulAlgHom k H a)
  generalize Bialgebra.comulAlgHom k H a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
      Algebra.smul_def, tensorPoint_tmul, AlgHom.comp_apply, Algebra.ofId_apply,
      map_mul, AlgHom.commutes]

/-- Translations of the base whose pullbacks admit field automorphisms
upstairs form a subgroup of the points of the original group. -/
def subgroupOfLiftedTranslations (j : H →ₐ[k] K) :
    letI : Group (H →ₐ[k] k) := hopfPointGroup
    Subgroup (H →ₐ[k] k) := by
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] K) := hopfPointGroup
  refine {
    carrier := {p | ∃ e : K ≃ₐ[k] K, e.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom}
    one_mem' := ?one
    mul_mem' := ?mul
    inv_mem' := ?inv }
  case one =>
    refine ⟨AlgEquiv.refl, ?_⟩
    change j = j.comp (hopfTranslation (1 : H →ₐ[k] k)).toAlgHom
    rw [eval_hopfTranslation]
    change j = (1 : H →ₐ[k] K) * j
    exact (one_mul j).symm
  case mul =>
    rintro p q ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e.trans f, ?_⟩
    calc
      (e.trans f).toAlgHom.comp j =
          (f.toAlgHom.comp j).comp (hopfTranslation p).toAlgHom := by
        change f.toAlgHom.comp (e.toAlgHom.comp j) = _
        rw [he, AlgHom.comp_assoc]
      _ = (j.comp (hopfTranslation q).toAlgHom).comp (hopfTranslation p).toAlgHom := by rw [hf]
      _ = j.comp (hopfTranslation (p * q)).toAlgHom := by
        rw [eval_hopfTranslation, eval_hopfTranslation, eval_hopfTranslation]
        change ((Algebra.ofId k K).comp p) * (((Algebra.ofId k K).comp q) * j) =
          ((Algebra.ofId k K).comp (p * q)) * j
        rw [show (Algebra.ofId k K).comp (p * q) = ((Algebra.ofId k K).comp p) *
          ((Algebra.ofId k K).comp q) from hopfPointMul_postcompose _ _ _, mul_assoc]
  case inv =>
    rintro p ⟨e, he⟩
    refine ⟨e.symm, AlgHom.ext fun a => ?_⟩
    have hp : hopfInversePoint p = p⁻¹ := by
      apply AlgHom.ext
      intro a
      change (hopfInversePoint p) a = p (hopfAntipodeAlgHom k H a)
      rw [hopfInversePoint_apply, hopfAntipodeAlgHom_apply]
    change e.symm (j a) = j (hopfTranslation p⁻¹ a)
    rw [← hp, hopfTranslation_inversePoint]
    apply e.injective
    rw [e.apply_symm_apply, show e (j ((hopfTranslation p).symm a)) =
      j (hopfTranslation p ((hopfTranslation p).symm a)) from AlgHom.congr_fun he _,
      AlgEquiv.apply_symm_apply]

/-- Given translated coordinates in an integral extension of the principal
chart, the literal translation extends to a map of fraction fields. -/
theorem exists_fractionTranslation_of_chart {H' S : Type*} [CommRing H'] [CommRing S] [IsDomain S]
    [Algebra H H'] [Algebra H' S] [Algebra.IsIntegral H' S] [Algebra k S] [Algebra S K]
    [IsScalarTower k S K] [IsFractionRing S K] (d : H) [IsLocalization.Away d H']
    (j : H →ₐ[k] K) (hj : Function.Injective j)
    (hChart : ∀ a, algebraMap S K (algebraMap H' S (algebraMap H H' a)) = j a)
    (p : H →ₐ[k] k) (f : S →ₐ[k] K)
    (hf : ∀ a, f (algebraMap H' S (algebraMap H H' a)) = j (hopfTranslation p a)) :
    ∃ F : K →ₐ[k] K, (∀ a : S, F (algebraMap S K a) = f a) ∧
      F.comp j = j.comp (hopfTranslation p).toAlgHom := by
  have hInj : Function.Injective fun a : H => f (algebraMap H' S (algebraMap H H' a)) := by
    have h := hj.comp (hopfTranslation p).injective
    simpa only [Function.comp_def, ← hf] using h
  obtain ⟨F, hF⟩ := exists_integralPrincipalChartFractionMap (K := K) d f hInj
  refine ⟨F, hF, AlgHom.ext fun a => ?_⟩
  change F (j a) = j (hopfTranslation p a)
  rw [← hChart a, hF, hf]

end EValuesFactorization
