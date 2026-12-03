import EValuesFactorization.FractionGaussRootInverse
import EValuesFactorization.LiftedCorootPoint

/-! The simple-root Gauss formulas determine a lift on the covered function field. -/

noncomputable section

open WideE
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 160000

namespace EValuesFactorization

variable {k H A B C W K : Type*} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [AddCommGroup W]
  [Field K] [Algebra k K]

local notation "D" => (AddMonoidAlgebra k W)
local notation "S" => ((A ⊗[k] D) ⊗[k] C)
local notation "l" => (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft : A →ₐ[k] S)
local notation "m" => (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight : D →ₐ[k] S)

private theorem gaussDenominator_of_augmentedAlgebra {R : Type*} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (e : R →ₐ[k] k) (s : R) (hs : e s = 0) (a : k) :
    1 + algebraMap k K a * algebraMap R K s ≠ 0 := by
  let b := (1 : R) + algebraMap k R a * s
  have hb : b ≠ 0 := by
    intro h
    have hOne : e b = 1 := by simp only [b, map_add, map_one, map_mul, hs, mul_zero, add_zero]
    exact one_ne_zero (hOne.symm.trans ((congrArg e h).trans (map_zero e)))
  have hImage : algebraMap R K b ≠ 0 := by
    intro h
    exact hb (IsFractionRing.injective R K (h.trans (map_zero (algebraMap R K)).symm))
  simpa only [b, map_add, map_one, map_mul, ← IsScalarTower.algebraMap_apply k R K] using hImage
set_option maxHeartbeats 900000 in
/-- The denominator of a simple-root update on the generic chart is nonzero.
It evaluates to one at the identity of the chart. -/
theorem gaussFraction_denominator_ne_zero [IsDomain S] [Algebra S K] [IsScalarTower k S K]
    [IsFractionRing S K] (ξ : A) (hξ : Bialgebra.counitAlgHom k A ξ = 0) (a : k) :
    1 + algebraMap k K a * algebraMap S K (l ξ) ≠ 0 := by
  let e : S →ₐ[k] k := tripleChartPoint (Bialgebra.counitAlgHom k A)
    (Bialgebra.counitAlgHom k D) (Bialgebra.counitAlgHom k C)
  have he : e (l ξ) = 0 := by
    change e ((ξ ⊗ₜ[k] (1 : D)) ⊗ₜ[k] (1 : C)) = 0
    simp only [e, tripleChartPoint_tmul, hξ, map_one, zero_mul]
  exact gaussDenominator_of_augmentedAlgebra e (l ξ) he a

set_option maxHeartbeats 1800000 in
/-- A Gauss update on generic coordinates yields a covering field map and
the exact transformation laws for the selected coordinate and every torus character. -/
theorem exists_fractionGaussRootMap {H' : Type*} [CommRing H'] [IsDomain S] [Algebra H H']
    [Algebra H' S] [Algebra.IsIntegral H' S] [Algebra S K] [IsScalarTower k S K] [IsFractionRing S K]
    (d : H) [IsLocalization.Away d H'] (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] D) (ξ : A) (ν : W →+ ℤ) (p : H →ₐ[k] k) (v : Kˣ)
    (L' : A →ₐ[k] K) (U' : C →ₐ[k] K) :
    let j := IsScalarTower.toAlgHom k S K
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    let j₀ := j.comp P
    let D' := hopfPointMul (latticeCorootPoint ν v) (j.comp m)
    let b := j (l ξ)
    (∀ a, algebraMap H' S (algebraMap H H' a) = P a) → Function.Injective j₀ →
    L' ξ = b / (v : K) →
    hopfPointMul ((Algebra.ofId k K).comp p) j₀ =
      (tripleChartPoint L' (D'.comp i) U').comp (tripleHopfProduct πL πD πU) →
    ∃ F : K →ₐ[k] K, F.comp j₀ = j₀.comp (hopfTranslation p).toAlgHom ∧
      F b = b / (v : K) ∧ ∀ w : W,
        F (j (m (AddMonoidAlgebra.single w 1))) = (v : K) ^ (ν w) * j (m (AddMonoidAlgebra.single w 1)) := by
  intro j c P j₀ D' b hChart hInj hξ hUpdate
  let f := tripleChartPoint L' D' U'
  have hf : f.comp P = j₀.comp (hopfTranslation p).toAlgHom := by
    change f.comp (c.comp (tripleHopfProduct πL πD πU)) = _
    rw [← AlgHom.comp_assoc, show f.comp c = tripleChartPoint L' (D'.comp i) U' from
      tripleChartPoint_comp_middle i L' D' U', ← hUpdate, eval_hopfTranslation]
  have hChart' (a : H) : algebraMap S K (algebraMap H' S (algebraMap H H' a)) = j₀ a :=
    congrArg j (hChart a)
  obtain ⟨F, hF, hLift⟩ := exists_fractionTranslation_of_chart (H' := H') («S» := S) d j₀ hInj hChart' p f
    (fun a => (congrArg f (hChart a)).trans (AlgHom.congr_fun hf a))
  refine ⟨F, hLift, ?_, ?_⟩
  · change F (algebraMap S K (l ξ)) = _
    rw [hF]
    change f ((ξ ⊗ₜ[k] (1 : D)) ⊗ₜ[k] (1 : C)) = _
    simpa only [f, tripleChartPoint_tmul, map_one, mul_one] using hξ
  · intro w
    let x := AddMonoidAlgebra.single w (1 : k)
    change F (algebraMap S K (m x)) = _
    rw [hF]
    have hEval : f (m x) = D' x := by
      change f (((1 : A) ⊗ₜ[k] x) ⊗ₜ[k] (1 : C)) = _
      simp only [f, tripleChartPoint_tmul, map_one, one_mul, mul_one]
    have hComul : Coalgebra.comul (R := k) x = x ⊗ₜ[k] x := by
      simp [x, AddMonoidAlgebra.comul_single, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    rw [hEval]
    change tensorPoint (latticeCorootPoint ν v) (j.comp m) (Coalgebra.comul (R := k) x) = _
    rw [hComul, tensorPoint_tmul]
    simp only [x, latticeCorootPoint_single, Units.val_zpow_eq_zpow_val, AlgHom.comp_apply]

set_option maxHeartbeats 1500000 in
/-- A polynomial root family with the Gauss updates on the enlarged chart
acts by automorphisms of its covering function field. -/
theorem rootFamily_le_subgroupOfLiftedTranslations {H' : Type*} [CommRing H'] [IsDomain S]
    [Algebra H H'] [Algebra H' S] [Algebra.IsIntegral H' S] [Algebra S K]
    [IsScalarTower k S K] [IsFractionRing S K]
    (d : H) [IsLocalization.Away d H'] (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πU : H →ₐc[k] C)
    (i : B →ₐ[k] D) (chart : Localization.Away d ≃ₐ[k] ((A ⊗[k] B) ⊗[k] C))
    (hChart : ∀ x : H, chart (algebraMap H (Localization.Away d) x) = tripleHopfProduct πL πD πU x)
    (ξ : A) (hξ : Bialgebra.counitAlgHom k A ξ = 0) (ν : W →+ ℤ) (x : k → H →ₐ[k] k)
    (hx : ∀ a b, hopfPointMul (x a) (x b) = x (a + b)) (hx₀ : x 0 = hopfPointOne) :
    let j := IsScalarTower.toAlgHom k S K
    let c := Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) i) (AlgHom.id k C)
    let P := c.comp (tripleHopfProduct πL πD πU)
    let j₀ := j.comp P
    let b := j (l ξ)
    (∀ y : H, algebraMap H' S (algebraMap H H' y) = P y) → Function.Injective j₀ →
    (∀ (a : k) (v : Kˣ), (v : K) = 1 + algebraMap k K a * b →
      ∃ (L' : A →ₐ[k] K) (U' : C →ₐ[k] K), L' ξ = b / (v : K) ∧
        hopfPointMul ((Algebra.ofId k K).comp (x a)) j₀ =
          (tripleChartPoint L' ((hopfPointMul (latticeCorootPoint ν v) (j.comp m)).comp i) U').comp
            (tripleHopfProduct πL πD πU)) →
    Set.range x ⊆ (subgroupOfLiftedTranslations j₀ : Set (H →ₐ[k] k)) := by
  intro j c P j₀ b hAlgebra hInj hUpdate
  have hv (a : k) : 1 + algebraMap k K a * b ≠ 0 := gaussFraction_denominator_ne_zero ξ hξ a
  let t (w : W) := j (m (AddMonoidAlgebra.single w 1))
  have hLift (a : k) : ∃ F : K →ₐ[k] K, F.comp j₀ = j₀.comp (hopfTranslation (x a)).toAlgHom ∧
      F b = b / (1 + algebraMap k K a * b) ∧
        ∀ w, F (t w) = (1 + algebraMap k K a * b) ^ (ν w) * t w := by
    let v := Units.mk0 (1 + algebraMap k K a * b) (hv a)
    obtain ⟨L', U', hLeft, hLower⟩ := hUpdate a v rfl
    exact exists_fractionGaussRootMap d πL πD πU i ξ ν (x a) v L' U' hAlgebra hInj hLeft hLower
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  rintro _ ⟨a, rfl⟩
  obtain ⟨f, hf, hfb, hft⟩ := hLift a
  obtain ⟨g, hg, hgb, hgt⟩ := hLift (-a)
  have hInv : x (-a) = (x a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    change hopfPointMul (x (-a)) (x a) = hopfPointOne
    rw [hx, neg_add_cancel, hx₀]
  have hp : hopfInversePoint (x a) = (x a)⁻¹ := by
    apply AlgHom.ext
    intro y
    change hopfInversePoint (x a) y = x a (hopfAntipodeAlgHom k H y)
    rw [hopfInversePoint_apply, hopfAntipodeAlgHom_apply]
  rw [hInv, ← hp, hopfTranslation_inversePoint] at hg
  obtain ⟨e, he, _⟩ := exists_fractionGaussRootTranslationEquiv πL πD πU i chart hChart
    (x a) a b ν f g hf hg (fun a _ => hv a) hfb hgb hft hgt
  exact ⟨e, by simpa only [he] using hf⟩

end EValuesFactorization
