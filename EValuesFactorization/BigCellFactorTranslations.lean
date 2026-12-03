import EValuesFactorization.ExtendedBigCellFractionUniqueness
import EValuesFactorization.PrincipalChartTranslations
import EValuesFactorization.LiftedRootGaussPoint
import WideE.GaloisKernelReduction

/-! Translations preserving the big cell lift by acting on its literal factors. -/

noncomputable section

open WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H A B B' C S K : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing S] [IsDomain S] [Algebra k S] [Field K] [Algebra k K] [Algebra S K]
  [IsScalarTower k S K] [IsFractionRing S K]

/-- A chart automorphism lying over a lower group translation gives a field lift. -/
theorem mem_liftedTranslations_of_chartEquiv (P : H →ₐ[k] S) (p : H →ₐ[k] k)
    (e : S ≃ₐ[k] S) (h : e.toAlgHom.comp P = P.comp (hopfTranslation p).toAlgHom) :
    p ∈ subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k S K).comp P) := by
  let g : K ≃ₐ[k] K := IsFractionRing.algEquivOfAlgEquiv e
  refine ⟨g, AlgHom.ext fun a => ?_⟩
  change g (algebraMap S K (P a)) = algebraMap S K (P (hopfTranslation p a))
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  exact congrArg (algebraMap S K) (AlgHom.congr_fun h a)

section Triple

variable [CharZero k] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing B'] [HopfAlgebra k B'] [CommRing C] [HopfAlgebra k C]

local notation "Chart" => ((A ⊗[k] B') ⊗[k] C)

theorem tripleChartPoint_factorEquiv {R : Type*} [CommRing R] [Algebra k R]
    (a : A ≃ₐ[k] A) (b : B' ≃ₐ[k] B') (c : C ≃ₐ[k] C)
    (l : A →ₐ[k] R) (m : B' →ₐ[k] R) (r : C →ₐ[k] R) :
    (tripleChartPoint l m r).comp (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr a b) c).toAlgHom =
      tripleChartPoint (l.comp a.toAlgHom) (m.comp b.toAlgHom) (r.comp c.toAlgHom) := by
  have hInner (x : A) (y : B') : (Algebra.TensorProduct.congr a b).toAlgHom (x ⊗ₜ[k] y) =
      a x ⊗ₜ[k] b y := Algebra.TensorProduct.map_tmul a.toAlgHom b.toAlgHom x y
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext'
    intro x y
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgEquiv.coe_algHom,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one, tripleChartPoint_tmul, mul_one]
    change (tripleChartPoint l m r) ((Algebra.TensorProduct.congr a b).toAlgHom
      (x ⊗ₜ[k] y) ⊗ₜ[k] (1 : C)) = _
    rw [hInner, tripleChartPoint_tmul, map_one, mul_one]
  · apply AlgHom.ext
    intro x
    change tripleChartPoint l m r
      ((Algebra.TensorProduct.congr (Algebra.TensorProduct.congr a b) c) ((1 ⊗ₜ[k] 1) ⊗ₜ[k] x)) =
        tripleChartPoint (l.comp a.toAlgHom) (m.comp b.toAlgHom) (r.comp c.toAlgHom) ((1 ⊗ₜ[k] 1) ⊗ₜ[k] x)
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, tripleChartPoint_tmul,
      map_one, one_mul, AlgHom.comp_apply, AlgEquiv.coe_algHom]
    change (tripleChartPoint l m r) ((Algebra.TensorProduct.congr a b).toAlgHom
      ((1 : A) ⊗ₜ[k] (1 : B')) ⊗ₜ[k] c x) = _
    rw [hInner, map_one, map_one, tripleChartPoint_tmul, map_one, map_one, one_mul, one_mul]

set_option maxHeartbeats 850000 in
/-- Translation by a left unipotent point alters only the first factor of the big cell. -/
theorem leftFactor_mem_liftedTranslations [IsDomain Chart] [Algebra Chart K]
    [IsScalarTower k Chart K] [IsFractionRing Chart K]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] B') (p : A →ₐ[k] k) :
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    p.comp (πL : H →ₐ[k] A) ∈
      subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k Chart K).comp P) := by
  intro c P
  let l : A →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
  let m : B' →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] Chart := Algebra.TensorProduct.includeRight
  let e := Algebra.TensorProduct.congr (Algebra.TensorProduct.congr (hopfTranslation p) (AlgEquiv.refl : B' ≃ₐ[k] B'))
    (AlgEquiv.refl : C ≃ₐ[k] C)
  have hId : tripleChartPoint l m r = AlgHom.id k Chart := by
    simpa only [AlgHom.id_comp] using tripleChartPoint_of_algHom (AlgHom.id k Chart)
  have hE : tripleChartPoint (l.comp (hopfTranslation p).toAlgHom) m r = e.toAlgHom := by
    have h := tripleChartPoint_factorEquiv (hopfTranslation p) (AlgEquiv.refl : B' ≃ₐ[k] B')
      (AlgEquiv.refl : C ≃ₐ[k] C) l m r
    simpa only [e, hId, AlgHom.id_comp, AlgEquiv.refl_toAlgHom, AlgHom.comp_id] using h.symm
  have hP : P = (tripleChartPoint l (m.comp i) r).comp (tripleHopfProduct πL πD πU) := by
    rw [← tripleChartPoint_comp_middle, hId, AlgHom.id_comp]
  apply mem_liftedTranslations_of_chartEquiv P _ e
  rw [eval_hopfTranslation, hP, ← AlgHom.comp_assoc]
  have hComp : e.toAlgHom.comp (tripleChartPoint l (m.comp i) r) =
      tripleChartPoint (l.comp (hopfTranslation p).toAlgHom) (m.comp i) r := by
    rw [← tripleChartPoint_comp_middle, ← AlgHom.comp_assoc, hId, AlgHom.comp_id, ← hE,
      tripleChartPoint_comp_middle]
  rw [hComp, tripleChartPoint_comp_tripleHopfProduct, tripleChartPoint_comp_tripleHopfProduct,
    eval_hopfTranslation, hopfPointMul_comp_of_bialgHom]
  have hp : (((Algebra.ofId k Chart).comp p).comp (πL : H →ₐ[k] A)) =
      (Algebra.ofId k Chart).comp (p.comp (πL : H →ₐ[k] A)) := AlgHom.comp_assoc _ _ _
  rw [hp, hopfPointMul_assoc]

set_option maxHeartbeats 1300000 in
/-- Translation by a torus point lifts by conjugating the first factor and
translating the enlarged torus by a point above the prescribed one. -/
theorem torusFactor_mem_liftedTranslations [IsDomain Chart] [Algebra Chart K]
    [IsScalarTower k Chart K] [IsFractionRing Chart K]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐc[k] B') (p : B' →ₐ[k] k) (α : A ≃ₐ[k] A) :
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] B')) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    let l : A →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let p₀ := (p.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)
    let p₁ := (Algebra.ofId k Chart).comp p₀
    hopfPointMul ((l.comp α.toAlgHom).comp (πL : H →ₐ[k] A)) p₁ =
      hopfPointMul p₁ (l.comp (πL : H →ₐ[k] A)) →
      p₀ ∈ subgroupOfLiftedTranslations ((IsScalarTower.toAlgHom k Chart K).comp P) := by
  intro c P l p₀ p₁ hConj
  let m : B' →ₐ[k] Chart := Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
  let r : C →ₐ[k] Chart := Algebra.TensorProduct.includeRight
  let b := hopfTranslation p
  let e := Algebra.TensorProduct.congr (Algebra.TensorProduct.congr α b) (AlgEquiv.refl : C ≃ₐ[k] C)
  have hId : tripleChartPoint l m r = AlgHom.id k Chart := by
    simpa only [AlgHom.id_comp] using tripleChartPoint_of_algHom (AlgHom.id k Chart)
  have hE : tripleChartPoint (l.comp α.toAlgHom) (m.comp b.toAlgHom) r = e.toAlgHom := by
    have h := tripleChartPoint_factorEquiv α b (AlgEquiv.refl : C ≃ₐ[k] C) l m r
    change _ = tripleChartPoint (l.comp α.toAlgHom) (m.comp b.toAlgHom) (r.comp (AlgHom.id k C)) at h
    rw [hId, AlgHom.id_comp, AlgHom.comp_id] at h
    exact h.symm
  have hP : P = (tripleChartPoint l (m.comp (i : B →ₐ[k] B')) r).comp (tripleHopfProduct πL πD πU) := by
    rw [← tripleChartPoint_comp_middle, hId, AlgHom.id_comp]
  have hComp : e.toAlgHom.comp (tripleChartPoint l (m.comp (i : B →ₐ[k] B')) r) =
      tripleChartPoint (l.comp α.toAlgHom) ((m.comp b.toAlgHom).comp (i : B →ₐ[k] B')) r := by
    rw [← tripleChartPoint_comp_middle, ← AlgHom.comp_assoc, hId, AlgHom.comp_id, ← hE,
      tripleChartPoint_comp_middle]
  apply mem_liftedTranslations_of_chartEquiv P p₀ e
  rw [eval_hopfTranslation, hP, ← AlgHom.comp_assoc, hComp, tripleChartPoint_comp_tripleHopfProduct,
    tripleChartPoint_comp_tripleHopfProduct]
  have hD₀ : (((m.comp b.toAlgHom).comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) =
      hopfPointMul p₁ ((m.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)) := by
    rw [show b.toAlgHom = (hopfTranslation p).toAlgHom from rfl, eval_hopfTranslation,
      hopfPointMul_comp_of_bialgHom, hopfPointMul_comp_of_bialgHom]
    rfl
  let t := (m.comp (i : B →ₐ[k] B')).comp (πD : H →ₐ[k] B)
  let v := r.comp (πU : H →ₐ[k] C)
  let y := (l.comp α.toAlgHom).comp (πL : H →ₐ[k] A)
  rw [hD₀]
  change hopfPointMul y (hopfPointMul (hopfPointMul p₁ t) v) =
    hopfPointMul p₁ (hopfPointMul (l.comp (πL : H →ₐ[k] A)) (hopfPointMul t v))
  rw [hopfPointMul_assoc p₁ t v, ← hopfPointMul_assoc y p₁ (hopfPointMul t v), hConj,
    hopfPointMul_assoc]

/-- Two points in the enlarged chart above the same lower point have the
same unipotent coordinates. Their torus coordinates differ by a kernel point. -/
theorem exists_torusDeckCorrection {J : Type*} [CommRing J] [Algebra k J]
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐc[k] B') {d : H} (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ a : H, chart (algebraMap H (Localization.Away d) a) = tripleHopfProduct πL πD πU a)
    {l l' : A →ₐ[k] J} {m m' : B' →ₐ[k] J} {r r' : C →ₐ[k] J}
    (h : (tripleChartPoint l (m.comp (i : B →ₐ[k] B')) r).comp (tripleHopfProduct πL πD πU) =
      (tripleChartPoint l' (m'.comp (i : B →ₐ[k] B')) r').comp (tripleHopfProduct πL πD πU)) :
    l = l' ∧ r = r' ∧ ∃ c : B' →ₐ[k] J, c.comp (i : B →ₐ[k] B') = hopfPointOne ∧
      hopfPointMul c m = m' := by
  letI : Group (B' →ₐ[k] J) := hopfPointGroup
  letI : Group (B →ₐ[k] J) := hopfPointGroup
  obtain ⟨hl, hm, hr⟩ := tripleChartPoint_injective_on_product πL πD πU chart hChart h
  let q := hopfPointPrecompose (A := J) i
  let c := m' * m⁻¹
  refine ⟨hl, hr, c, ?_, ?_⟩
  · have hm' : q m = q m' := hm
    change q (m' * m⁻¹) = 1
    rw [map_mul, map_inv, hm', mul_inv_cancel]
  · change (m' * m⁻¹) * m = m'
    rw [mul_assoc, inv_mul_cancel, mul_one]

end Triple

end EValuesFactorization
