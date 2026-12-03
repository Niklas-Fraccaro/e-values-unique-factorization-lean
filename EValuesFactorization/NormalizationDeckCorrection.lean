import EValuesFactorization.BigCellFactorTranslations
import EValuesFactorization.RegularCoverTranslation

/-! Fibers on the enlarged big cell admit deck corrections on the whole normalization. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H A B B' C S K : Type*} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing B'] [HopfAlgebra k B'] [CommRing C] [HopfAlgebra k C]
  [CommRing S] [Algebra k S] [Algebra H S] [IsScalarTower k H S]
  [Algebra.IsIntegral H S] [IsIntegrallyClosed S] [Field K] [Algebra k K]
  [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]

local notation "Chart" => ((A ⊗[k] B') ⊗[k] C)
local notation "i₀" => (IsScalarTower.toAlgHom k H S)

set_option maxHeartbeats 1700000 in
/-- Above the big cell, two prescribed points over the same lower point
are related by a literal torus-kernel translation of the normal cover. -/
theorem exists_normalizationDeckCorrection_of_bigCell [Algebra S Chart] [IsScalarTower k S Chart]
    [Algebra Chart K] [IsScalarTower k Chart K] [IsScalarTower S Chart K] [IsFractionRing Chart K]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C) (i : B →ₐc[k] B')
    {d : H} (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    [IsLocalization.Away (algebraMap H S d) Chart] (p q : S →ₐ[k] k)
    (hp : p (algebraMap H S d) ≠ 0) (hSame : q.comp i₀ = p.comp i₀) :
    let b := IsScalarTower.toAlgHom k S Chart
    let t := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] B')) (AlgHom.id k C)
    b.comp i₀ = t.comp (tripleHopfProduct πL πD πU) →
      ∃ δ : S ≃ₐ[k] S, δ.toAlgHom.comp i₀ = i₀ ∧ q.comp δ.toAlgHom = p := by
  intro b t hAbove
  let dS := algebraMap H S d
  let e₀ := IsLocalization.algEquiv (Submonoid.powers dS) (Localization.Away dS) Chart
  let e := e₀.restrictScalars k
  have hE (a : S) : e (algebraMap S (Localization.Away dS) a) = b a := e₀.commutes a
  have hq : q dS ≠ 0 := by
    change (q.comp i₀) d ≠ 0
    exact (AlgHom.congr_fun hSame d).trans_ne hp
  let p' := (localizationAwayUnitEval p dS (isUnit_iff_ne_zero.mpr hp)).comp e.symm.toAlgHom
  let q' := (localizationAwayUnitEval q dS (isUnit_iff_ne_zero.mpr hq)).comp e.symm.toAlgHom
  have hp' : p'.comp b = p := by
    apply AlgHom.ext
    intro a
    change (localizationAwayUnitEval p dS (isUnit_iff_ne_zero.mpr hp)) (e.symm (b a)) = _
    rw [← hE, e.symm_apply_apply, localizationAwayUnitEval_algebraMap]
  have hq' : q'.comp b = q := by
    apply AlgHom.ext
    intro a
    change (localizationAwayUnitEval q dS (isUnit_iff_ne_zero.mpr hq)) (e.symm (b a)) = _
    rw [← hE, e.symm_apply_apply, localizationAwayUnitEval_algebraMap]
  let l : A →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let m : B' →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] Chart := Algebra.TensorProduct.includeRight
  have hQ : tripleChartPoint (q'.comp l) (q'.comp m) (q'.comp r) = q' := tripleChartPoint_of_algHom q'
  have hP : tripleChartPoint (p'.comp l) (p'.comp m) (p'.comp r) = p' := tripleChartPoint_of_algHom p'
  have hLower :
      (tripleChartPoint (q'.comp l) ((q'.comp m).comp (i : B →ₐ[k] B')) (q'.comp r)).comp (tripleHopfProduct πL πD πU) =
      (tripleChartPoint (p'.comp l) ((p'.comp m).comp (i : B →ₐ[k] B')) (p'.comp r)).comp (tripleHopfProduct πL πD πU) := by
    rw [← tripleChartPoint_comp_middle (i : B →ₐ[k] B') (q'.comp l) (q'.comp m) (q'.comp r),
      ← tripleChartPoint_comp_middle (i : B →ₐ[k] B') (p'.comp l) (p'.comp m) (p'.comp r), hQ, hP,
      AlgHom.comp_assoc, AlgHom.comp_assoc]
    change q'.comp (t.comp (tripleHopfProduct πL πD πU)) = p'.comp (t.comp (tripleHopfProduct πL πD πU))
    rw [← hAbove, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hq', hp']
    exact hSame
  obtain ⟨hl, hr, c, hc, hm⟩ := exists_torusDeckCorrection πL πD πU i chart hChart hLower
  let u := hopfTranslation c
  let δ := Algebra.TensorProduct.congr (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[k] A) u)
    (AlgEquiv.refl : C ≃ₐ[k] C)
  have hMark : q'.comp δ.toAlgHom = p' := by
    have h := tripleChartPoint_factorEquiv (AlgEquiv.refl : A ≃ₐ[k] A) u (AlgEquiv.refl : C ≃ₐ[k] C)
      (q'.comp l) (q'.comp m) (q'.comp r)
    rw [hQ] at h
    change q'.comp δ.toAlgHom = tripleChartPoint (q'.comp l) ((q'.comp m).comp u.toAlgHom) (q'.comp r) at h
    have hm' : (q'.comp m).comp u.toAlgHom = p'.comp m := by
      change (q'.comp m).comp (hopfTranslation c).toAlgHom = _
      rw [eval_hopfTranslation]
      exact hm
    rw [hl, hr, hm', hP] at h
    exact h
  have hId : tripleChartPoint l m r = AlgHom.id k Chart := by
    simpa only [AlgHom.id_comp] using tripleChartPoint_of_algHom (AlgHom.id k Chart)
  have hEq : tripleChartPoint l (m.comp u.toAlgHom) r = δ.toAlgHom := by
    have h := tripleChartPoint_factorEquiv (AlgEquiv.refl : A ≃ₐ[k] A) u (AlgEquiv.refl : C ≃ₐ[k] C) l m r
    simpa only [δ, hId, AlgHom.id_comp, AlgEquiv.refl_toAlgHom, AlgHom.comp_id] using h.symm
  have hm₀ : (m.comp u.toAlgHom).comp (i : B →ₐ[k] B') = m.comp (i : B →ₐ[k] B') := by
    change (m.comp (hopfTranslation c).toAlgHom).comp (i : B →ₐ[k] B') = _
    rw [eval_hopfTranslation, hopfPointMul_comp_of_bialgHom, AlgHom.comp_assoc, hc, hopfPointOne_postcompose]
    exact hopfPointMul_one_left _
  have hFix : δ.toAlgHom.comp (b.comp i₀) = b.comp i₀ := by
    rw [hAbove, ← AlgHom.comp_assoc, ← hEq, tripleChartPoint_comp_middle, hm₀,
      ← tripleChartPoint_comp_middle, hId, AlgHom.id_comp]
  obtain ⟨F, hF, hRestrict⟩ := exists_regularCoverDeckEquiv_of_chartEquiv (K := K) δ hFix
  refine ⟨F, hF, ?_⟩
  rw [← hq', AlgHom.comp_assoc, hRestrict, ← AlgHom.comp_assoc, hMark, hp']

end EValuesFactorization
