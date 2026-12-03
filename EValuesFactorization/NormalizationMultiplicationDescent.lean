import EValuesFactorization.FractionTensorEmbedding
import EValuesFactorization.NormalizationMorphisms
import EValuesFactorization.UnramifiedTranslationDescent
import EValuesFactorization.UnramifiedCoveredPoints

/-! A geometric generic translation with its prescribed identity value descends to regular multiplication. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k K L A S A' S' : Type*} [Field k] [IsAlgClosed k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
  [CommRing A] [HopfAlgebra k A] [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S]
  [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K] [Algebra A S] [IsScalarTower k A S]
  [Algebra.IsIntegral A S] [IsIntegrallyClosed (S ⊗[k] S)]
  [CommRing A'] [CommRing S'] [Algebra A A'] [Algebra S S'] [Algebra A S'] [Algebra A' S']
  [IsScalarTower A A' S'] [IsScalarTower A S S'] [Algebra.FormallyUnramified A' S']

set_option maxHeartbeats 1500000 in
/-- The lift of generic left translation over a Galois extension of the
covering function field descends and extends to regular multiplication.
Its evaluation on the right at the chosen identity is the identity map. -/
theorem exists_normalizationMultiplication_of_geometricGenericTranslation (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (e : S →ₐ[k] k)
    (he : e (algebraMap A S d) ≠ 0) (f : S →ₐ[k] L ⊗[k] S) :
    let i := IsScalarTower.toAlgHom k A S
    let j := IsScalarTower.toAlgHom k S K
    let q := IsScalarTower.toAlgHom k K L
    let t := Algebra.TensorProduct.map j (AlgHom.id k S)
    let w := Algebra.TensorProduct.map q (AlgHom.id k S)
    let b := (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom k A)
    let p := tensorPoint (AlgHom.id k L) ((Algebra.ofId k L).comp e)
    f.comp i = w.comp (t.comp b) → p.comp f = q.comp j →
      ∃ D : S →ₐ[k] S ⊗[k] S, D.comp i = b ∧
        (tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp e)).comp D = AlgHom.id k S ∧
        w.comp (t.comp D) = f := by
  intro i j q t w b p hf heval
  let B := S ⊗[k] S
  letI : IsDomain B := tensorProduct_isDomain_of_isAlgClosed
  let J := FractionRing B
  let z := IsScalarTower.toAlgHom k B J
  have hd : j (algebraMap A S d) ≠ 0 := by
    have h : algebraMap A S d ≠ 0 := by
      intro hz
      exact he (hz ▸ map_zero e)
    intro hj
    exact h (IsFractionRing.injective S K (hj.trans (map_zero j).symm))
  obtain ⟨g, hg₀⟩ := exists_unramifiedLift_over_coefficientField (A' := A') (S' := S') d
    f (t.comp b) e j hf heval hd
  have hg : w.comp g = f := hg₀
  have hw : Function.Injective w :=
    TensorProduct.map_injective_of_flat_flat q.toLinearMap (LinearMap.id (R := k) (M := S))
      (algebraMap K L).injective Function.injective_id
  have hgb : g.comp i = t.comp b := by
    apply AlgHom.ext
    intro x
    apply hw
    exact (AlgHom.congr_fun hg (i x)).trans (AlgHom.congr_fun hf x)
  obtain ⟨v, hv₀, hvi⟩ := exists_fractionTensorEmbedding (k := k) (S := S) (K := K)
  have hv : v.comp t = z := hv₀
  have hLower : z.comp b = (v.comp g).comp i := by
    calc
      _ = (v.comp t).comp b := congrArg (fun m => m.comp b) hv.symm
      _ = v.comp (t.comp b) := AlgHom.comp_assoc _ _ _
      _ = v.comp (g.comp i) := congrArg (fun m => v.comp m) hgb.symm
      _ = _ := (AlgHom.comp_assoc _ _ _).symm
  obtain ⟨D, hD, _⟩ := existsUnique_regularMap_of_integral_extension b (v.comp g)
    (congrArg AlgHom.toRingHom hLower)
  have htg : t.comp D = g := by
    apply AlgHom.ext
    intro x
    apply hvi
    exact (AlgHom.congr_fun hv (D x)).trans (AlgHom.congr_fun hD x)
  refine ⟨D, ?_, ?_, by rw [htg, hg]⟩
  · apply AlgHom.ext
    intro x
    apply IsFractionRing.injective B J
    exact (AlgHom.congr_fun hD (i x)).trans (AlgHom.congr_fun hLower x).symm
  · let pK := tensorPoint (AlgHom.id k K) ((Algebra.ofId k K).comp e)
    have hp : p.comp w = q.comp pK := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [p, pK, w, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        tensorPoint_tmul, Algebra.ofId_apply, map_mul, AlgHom.commutes]
    have hEval : pK.comp g = j := by
      apply AlgHom.ext
      intro x
      apply (algebraMap K L).injective
      change (q.comp pK) (g x) = (q.comp j) x
      exact (AlgHom.congr_fun hp (g x)).symm.trans
        ((congrArg p (AlgHom.congr_fun hg x)).trans (AlgHom.congr_fun heval x))
    let pS := tensorPoint (AlgHom.id k S) ((Algebra.ofId k S).comp e)
    have hpS : pK.comp t = j.comp pS := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [pK, pS, t, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        tensorPoint_tmul, Algebra.ofId_apply, map_mul, AlgHom.commutes]
    change pS.comp D = AlgHom.id k S
    apply AlgHom.ext
    intro x
    apply IsFractionRing.injective S K
    exact (AlgHom.congr_fun hpS (D x)).symm.trans
      ((congrArg pK (AlgHom.congr_fun htg x)).trans (AlgHom.congr_fun hEval x))

set_option maxHeartbeats 1300000 in
/-- The right identity found by generic translation forces the left identity
by uniqueness at the same unramified identity point. -/
theorem leftIdentity_of_unramifiedMultiplication (d : A) [IsLocalization.Away d A']
    [IsLocalization.Away (algebraMap A S d) S'] (e : S →ₐ[k] k)
    (hd : Bialgebra.counitAlgHom k A d ≠ 0) (D : S →ₐ[k] S ⊗[k] S) :
    let i := IsScalarTower.toAlgHom k A S
    let eS := (Algebra.ofId k S).comp e
    D.comp i = (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom k A) →
    e.comp i = Bialgebra.counitAlgHom k A →
    (tensorPoint (AlgHom.id k S) eS).comp D = AlgHom.id k S →
    (tensorPoint eS (AlgHom.id k S)).comp D = AlgHom.id k S ∧ (tensorPoint e e).comp D = e := by
  intro i eS hD he hRight
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  let ℓ := tensorPoint eS (AlgHom.id k S)
  have hr : e.comp (tensorPoint (AlgHom.id k S) eS) = tensorPoint e e := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [eS, AlgHom.comp_apply, tensorPoint_tmul, map_mul, AlgHom.id_apply,
      Algebra.ofId_apply, AlgHom.commutes]
    rfl
  have hl : e.comp ℓ = tensorPoint e e := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [ℓ, eS, AlgHom.comp_apply, tensorPoint_tmul, map_mul, AlgHom.id_apply,
      Algebra.ofId_apply, AlgHom.commutes]
    rfl
  have hEval : (tensorPoint e e).comp D = e := by
    rw [← hr, AlgHom.comp_assoc, hRight, AlgHom.comp_id]
  have hComp : e.comp (ℓ.comp D) = e := by rw [← AlgHom.comp_assoc, hl, hEval]
  have hLower : (ℓ.comp D).comp i = i := by
    have hTensor : ℓ.comp (Algebra.TensorProduct.map i i) = tensorPoint (eS.comp i) i := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [ℓ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul, AlgHom.id_apply]
    rw [AlgHom.comp_assoc, hD, ← AlgHom.comp_assoc, hTensor,
      show eS.comp i = hopfPointOne by rw [show eS = (Algebra.ofId k S).comp e from rfl, AlgHom.comp_assoc, he]; rfl]
    exact hopfPointMul_one_left i
  let f : {f : S →ₐ[k] S // e.comp f = e} := ⟨ℓ.comp D, hComp⟩
  let g : {f : S →ₐ[k] S // e.comp f = e} := ⟨AlgHom.id k S, AlgHom.comp_id e⟩
  have hEq : f = g :=
    unramifiedCoveredPoint_injective (A' := A') (S' := S') d hd e e he hLower
  exact ⟨congrArg Subtype.val hEq, hEval⟩

end EValuesFactorization
