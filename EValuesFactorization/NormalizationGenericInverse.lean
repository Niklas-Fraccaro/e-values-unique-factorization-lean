import EValuesFactorization.FractionTensorEmbedding
import EValuesFactorization.NormalizationMorphisms
import Mathlib.FieldTheory.Galois.Infinite
import WideE.HopfScalarExtension

/-! Inverting generic left translation produces and descends the inverse of the generic cover point. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k K L S : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
  [CommRing S] [Algebra k S]

set_option maxHeartbeats 1300000 in
/-- When geometric left translation by a point over the smaller field is an
automorphism, the point that it sends to the identity is defined over that same small field. -/
theorem exists_genericInversePoint_of_translationEquiv
    (D : S →ₐ[k] S ⊗[k] S) (e : S →ₐ[k] k) (p : S →ₐ[k] K)
    (F : (L ⊗[k] S) ≃ₐ[L] (L ⊗[k] S)) :
    let j := IsScalarTower.toAlgHom k K L
    let u : S →ₐ[k] L ⊗[k] S := Algebra.TensorProduct.includeRight
    let pL := j.comp p
    (F.toAlgHom.restrictScalars k).comp u =
      (Algebra.TensorProduct.map pL (AlgHom.id k S)).comp D →
    ∃ q : S →ₐ[k] K, (tensorPoint p q).comp D = (Algebra.ofId k K).comp e := by
  intro j u pL hF
  let eL := (Algebra.ofId k L).comp e
  let r := (scalarExtendPoint (A := L) eL).comp F.symm.toAlgHom
  let qL := (r.restrictScalars k).comp u
  have hr : r.comp F.toAlgHom = scalarExtendPoint (A := L) eL := by
    apply AlgHom.ext
    intro x
    change (scalarExtendPoint (A := L) eL) (F.symm (F x)) = _
    rw [F.symm_apply_apply]
  have hEval (a : S →ₐ[k] L) :
      (((scalarExtendPoint (A := L) a).comp F.toAlgHom).restrictScalars k).comp u =
        (tensorPoint pL a).comp D := by
    have h : ((scalarExtendPoint (A := L) a).restrictScalars k).comp
        (Algebra.TensorProduct.map pL (AlgHom.id k S)) = tensorPoint pL a := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgHom.restrictScalars_apply, scalarExtendPoint_tmul, tensorPoint_tmul]
      rfl
    change ((scalarExtendPoint (A := L) a).restrictScalars k).comp
      ((F.toAlgHom.restrictScalars k).comp u) = _
    rw [hF, ← AlgHom.comp_assoc, h]
  have hRestrict (v : L ⊗[k] S →ₐ[L] L) :
      scalarExtendPoint (A := L) ((v.restrictScalars k).comp u) = v := by
    apply Algebra.TensorProduct.ext'
    intro a b
    calc
      _ = a * v ((1 : L) ⊗ₜ[k] b) := by
        rw [scalarExtendPoint_tmul]
        rfl
      _ = v (a ⊗ₜ[k] b) := by
        change algebraMap L L a * v ((1 : L) ⊗ₜ[k] b) = _
        rw [← v.commutes a, ← map_mul]
        change v ((a ⊗ₜ[k] (1 : S)) * ((1 : L) ⊗ₜ[k] b)) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hqL : (tensorPoint pL qL).comp D = eL := by
    rw [← hEval, hRestrict, hr]
    exact AlgHom.ext fun x => scalarExtendPoint_one_tmul eL x
  have hUnique (a : S →ₐ[k] L) (ha : (tensorPoint pL a).comp D = eL) : a = qL := by
    have hExt : (scalarExtendPoint (A := L) a).comp F.toAlgHom = r.comp F.toAlgHom := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro x
        exact ((scalarExtendPoint (A := L) a).comp F.toAlgHom).commutes x |>.trans
          ((r.comp F.toAlgHom).commutes x).symm
      · exact (hEval a).trans (ha.trans (by rw [hr]; exact (AlgHom.ext fun x =>
          scalarExtendPoint_one_tmul eL x).symm))
    apply AlgHom.ext
    intro x
    obtain ⟨y, hy⟩ := F.surjective (u x)
    have hv := AlgHom.congr_fun hExt y
    change (scalarExtendPoint (A := L) a) (F y) = r (F y) at hv
    rw [hy] at hv
    exact (scalarExtendPoint_one_tmul a x).symm.trans hv
  have hFixed (σ : L ≃ₐ[K] L) : (σ.restrictScalars k).toAlgHom.comp qL = qL := by
    let σₖ := (σ.restrictScalars k).toAlgHom
    have hp : σₖ.comp pL = pL := AlgHom.ext fun a => σ.commutes (p a)
    have he : σₖ.comp eL = eL := AlgHom.ext fun a => σₖ.commutes (e a)
    have hTensor : σₖ.comp (tensorPoint pL qL) = tensorPoint pL (σₖ.comp qL) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp only [AlgHom.comp_apply, tensorPoint_tmul, map_mul,
        show ∀ a, σₖ (pL a) = pL a from AlgHom.congr_fun hp]
    apply hUnique
    rw [← hTensor, AlgHom.comp_assoc, hqL, he]
  have hRange (x : S) : qL x ∈ j.range := by
    have hfix : qL x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => AlgHom.congr_fun (hFixed σ) x
    rw [InfiniteGalois.fixedField_bot] at hfix
    exact IntermediateField.mem_bot.mp hfix
  let E := AlgEquiv.ofInjective j (algebraMap K L).injective
  let q := E.symm.toAlgHom.comp (qL.codRestrict j.range hRange)
  have hq : j.comp q = qL := AlgHom.ext fun x =>
    congrArg Subtype.val (E.apply_symm_apply ((qL.codRestrict j.range hRange) x))
  refine ⟨q, AlgHom.ext fun x => ?_⟩
  apply (algebraMap K L).injective
  have hTensor : j.comp (tensorPoint p q) = tensorPoint pL qL := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, tensorPoint_tmul, map_mul, pL,
      show ∀ b, j (q b) = qL b from AlgHom.congr_fun hq]
  exact (AlgHom.congr_fun hTensor (D x)).trans
    ((AlgHom.congr_fun hqL x).trans (j.commutes (e x)).symm)

set_option maxHeartbeats 1300000 in
/-- The inverse of the generic cover point is integral over the original
group, so it extends to regular inversion of the cover. -/
theorem exists_normalizationInverse_of_genericInversePoint {A : Type*}
    [CommRing A] [HopfAlgebra k A] [Algebra A S] [IsScalarTower k A S] [Algebra.IsIntegral A S]
    [IsIntegrallyClosed S] [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]
    (D : S →ₐ[k] S ⊗[k] S) (e : S →ₐ[k] k) (q : S →ₐ[k] K) :
    let i := IsScalarTower.toAlgHom k A S
    let j := IsScalarTower.toAlgHom k S K
    let h := (Algebra.ofId k S).comp e
    D.comp i = (Algebra.TensorProduct.map i i).comp (Bialgebra.comulAlgHom k A) →
    e.comp i = Bialgebra.counitAlgHom k A →
    (tensorPoint h (AlgHom.id k S)).comp D = AlgHom.id k S →
    (tensorPoint j q).comp D = (Algebra.ofId k K).comp e →
    ∃ s : S →ₐ[k] S, j.comp s = q ∧ s.comp i = i.comp (hopfAntipodeAlgHom k A) ∧
      e.comp s = e := by
  intro i j h hD he hLeft hq
  let a := j.comp i
  let b := q.comp i
  have hTensor : (tensorPoint j q).comp (Algebra.TensorProduct.map i i) = tensorPoint a b := by
    apply Algebra.TensorProduct.ext'
    intro x y
    simp only [a, b, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, tensorPoint_tmul]
  have hInv : hopfPointMul a b = hopfPointOne := by
    have h := congrArg (fun u : S →ₐ[k] K => u.comp i) hq
    change ((tensorPoint j q).comp D).comp i = ((Algebra.ofId k K).comp e).comp i at h
    rwa [AlgHom.comp_assoc, hD, ← AlgHom.comp_assoc, hTensor, AlgHom.comp_assoc, he] at h
  letI : Group (A →ₐ[k] K) := hopfPointGroup
  have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hInv
  have hLift : j.comp (i.comp (hopfAntipodeAlgHom k A)) = q.comp i := by
    change j.comp (i.comp (hopfAntipodeAlgHom k A)) = b
    rw [← AlgHom.comp_assoc]
    exact hb.symm
  obtain ⟨s, hs, _⟩ := existsUnique_regularMap_of_integral_extension (i.comp (hopfAntipodeAlgHom k A)) q
    (congrArg AlgHom.toRingHom hLift)
  have hLower : s.comp i = i.comp (hopfAntipodeAlgHom k A) := by
    apply AlgHom.ext
    intro x
    apply IsFractionRing.injective S K
    exact (AlgHom.congr_fun hs (i x)).trans (AlgHom.congr_fun hLift x).symm
  have hRightInv : (tensorPoint (AlgHom.id k S) s).comp D = h := by
    apply AlgHom.ext
    intro x
    apply IsFractionRing.injective S K
    have hh : j.comp (tensorPoint (AlgHom.id k S) s) = tensorPoint j q := by
      apply Algebra.TensorProduct.ext'
      intro y z
      simp only [AlgHom.comp_apply, AlgHom.id_apply, tensorPoint_tmul, map_mul,
        show ∀ z, j (s z) = q z from AlgHom.congr_fun hs]
    exact (AlgHom.congr_fun hh (D x)).trans
      ((AlgHom.congr_fun hq x).trans (j.commutes (e x)).symm)
  refine ⟨s, hs, hLower, ?_⟩
  have h₁ : e.comp (tensorPoint (AlgHom.id k S) s) = tensorPoint e (e.comp s) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, AlgHom.id_apply, tensorPoint_tmul, map_mul]
  have h₂ : (e.comp s).comp (tensorPoint h (AlgHom.id k S)) = tensorPoint e (e.comp s) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [h, AlgHom.comp_apply, AlgHom.id_apply, tensorPoint_tmul, map_mul,
      Algebra.ofId_apply, AlgHom.commutes]
    rfl
  calc
    e.comp s = (e.comp s).comp ((tensorPoint h (AlgHom.id k S)).comp D) := by rw [hLeft, AlgHom.comp_id]
    _ = e.comp ((tensorPoint (AlgHom.id k S) s).comp D) := by
      rw [← AlgHom.comp_assoc, h₂, ← AlgHom.comp_assoc, h₁]
    _ = e := by rw [hRightInv]; exact AlgHom.ext fun a => e.commutes (e a)

end EValuesFactorization
