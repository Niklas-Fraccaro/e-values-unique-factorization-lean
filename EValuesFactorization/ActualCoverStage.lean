import EValuesFactorization.WidePVGroupTransition
import EValuesFactorization.EtaleStageMorphisms

/-! Descent of a realized relative cover to an actual Frobenius stage. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct LaurentSeries

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "L₀" => RatFunc (LaurentSeries k₀)
local notation "Q" => RamifiedLogBase k₀
local notation "P" => RamifiedRelativeStage k₀

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction wideCommonPrefactorLaurentAction
  wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096

private abbrev commonBaseInclusion {S T : Subalgebra R₀ WidePunctured} {q : ℕ} (h : S ≤ T) :
    P q S →ₐ[Q q] P q T :=
  ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion h)

private theorem commonBaseInclusion_comp {S T U : Subalgebra R₀ WidePunctured} {q : ℕ}
    (hST : S ≤ T) (hTU : T ≤ U) :
    (commonBaseInclusion (q := q) hTU).comp (commonBaseInclusion hST) =
      commonBaseInclusion (hST.trans hTU) := by
  have h : (wideCommonRamificationInclusion hTU q).comp (wideCommonRamificationInclusion hST q) =
      wideCommonRamificationInclusion (hST.trans hTU) q := by
    apply Algebra.TensorProduct.ext'
    intro s b
    rfl
  exact AlgHom.ext fun x => DFunLike.congr_fun h x

private theorem exists_commonBaseLift_at_stage
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    (S : ℕ → Subalgebra R₀ WidePunctured) (hSC : ∀ n, S n ≤ C) (hS : Monotone S)
    (hCover : ∀ a : C, ∃ n, (a : WidePunctured) ∈ S n)
    {A : Type} [CommRing A] [Algebra (Q q) A] [Algebra.FiniteType (Q q) A]
    (e : A →ₐ[Q q] P q C) (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧ ∃ f : A →ₐ[Q q] P q (S m),
      (commonBaseInclusion (hSC m)).comp f = e := by
  let j (i : ℕ) : P q (S i) →ₐ[Q q] P q C := commonBaseInclusion (hSC i)
  have hMono : Monotone (fun i => (j i).range) := by
    intro i l hi
    rintro x ⟨y, rfl⟩
    refine ⟨commonBaseInclusion (hS hi) y, ?_⟩
    exact DFunLike.congr_fun (commonBaseInclusion_comp (hS hi) (hSC l)) y
  have hUnion (x : P q C) : ∃ i, x ∈ (j i).range := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (j 0).range.zero_mem⟩
    | add x y hx hy =>
        obtain ⟨i, hi⟩ := hx
        obtain ⟨l, hl⟩ := hy
        exact ⟨max i l, (j (max i l)).range.add_mem
          (hMono (le_max_left _ _) hi) (hMono (le_max_right _ _) hl)⟩
    | tmul a b =>
        obtain ⟨i, hi⟩ := hCover a
        exact ⟨i, ⟨(⟨a.val, hi⟩ : S i) ⊗ₜ[R₀] b, rfl⟩⟩
  obtain ⟨i, g, hg⟩ := exists_stage_factor_of_finiteType (fun i => (j i).range) hMono hUnion e
  let E := AlgEquiv.ofInjective (j i) (wideCommonRamificationInclusion_injective (hSC i) q hq)
  let f := E.symm.toAlgHom.comp g
  have hf : (j i).comp f = e := by
    apply AlgHom.ext
    intro a
    exact (congrArg Subtype.val (E.apply_symm_apply (g a))).trans (DFunLike.congr_fun hg a)
  let m := max n i
  let h := hS (le_max_right n i)
  refine ⟨m, le_max_left n i, (commonBaseInclusion h).comp f, ?_⟩
  rw [← AlgHom.comp_assoc, commonBaseInclusion_comp h (hSC m)]
  exact hf

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

/-- A finite cover realized with prefactors in the exhausted Laurent algebra
embeds differentially into one later stage at the same ramification. The
embedding realizes exactly the original point in the Laurent–log field. -/
theorem exists_actualCoverStageEmbedding
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    (S : ℕ → Subalgebra R₀ WidePunctured) (hSC : ∀ n, S n ≤ C) (hS : Monotone S)
    (hCover : ∀ a : C, ∃ n, (a : WidePunctured) ∈ S n)
    (hStable : ∀ n x, x ∈ S n → widePuncturedDerivation x ∈ S n)
    {A : Type} [CommRing A] [Algebra k₀ A] [Algebra (Q q) A] [Algebra.FiniteType (Q q) A]
    (D : Derivation k₀ A A) (e : A →ₐ[Q q] P q C) (he : Function.Injective e)
    (hDiff : ∀ x, formalAmbientDerivation q hq.ne' (wideCommonRamificationRealization C q hq (e x)) =
      wideCommonRamificationRealization C q hq (e (D x))) (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧ ∃ f : A →ₐ[Q q] P q (S m), Function.Injective f ∧
      (∀ x, wideCommonRamificationRealization (S m) q hq (f x) =
        wideCommonRamificationRealization C q hq (e x)) ∧
      (∀ x, wideCommonRamificationDerivation (S m) q hq (hStable m) (f x) = f (D x)) := by
  obtain ⟨m, hnm, f, hf⟩ := exists_commonBaseLift_at_stage hq S hSC hS hCover e n
  have hReal (a : A) : wideCommonRamificationRealization (S m) q hq (f a) =
      wideCommonRamificationRealization C q hq (e a) := by
    exact (wideCommonRamificationInclusion_realization (hSC m) q hq (f a)).symm.trans
      (congrArg (wideCommonRamificationRealization C q hq) (DFunLike.congr_fun hf a))
  refine ⟨m, hnm, f, ?_, hReal, ?_⟩
  · intro a b hab
    apply he
    apply wideCommonRamificationRealization_injective C q hq
    rw [← hReal a, ← hReal b, hab]
  · intro a
    apply wideCommonRamificationRealization_injective (S m) q hq
    rw [← wideCommonRamificationRealization_differential, hReal a, hReal (D a)]
    exact hDiff a

/-- To descend a formal cover point to an actual stage, it suffices to realize
the images of algebra generators using prefactors in the chosen class. -/
theorem exists_actualCoverStageEmbedding_of_generators
    {C : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q)
    (S : ℕ → Subalgebra R₀ WidePunctured) (hSC : ∀ n, S n ≤ C) (hS : Monotone S)
    (hCover : ∀ a : C, ∃ n, (a : WidePunctured) ∈ S n)
    (hStable : ∀ n x, x ∈ S n → widePuncturedDerivation x ∈ S n)
    {A : Type} [CommRing A] [Algebra k₀ A] [Algebra (Q q) A] [Algebra.FiniteType (Q q) A]
    (D : Derivation k₀ A A) (p : A →ₐ[k₀] L₀) (hp : Function.Injective p)
    (hBase : ∀ a : Q q, p (algebraMap (Q q) A a) = wideCommonRamificationRealization C q hq
      (algebraMap (Q q) (P q C) a))
    (hDiff : ∀ x, formalAmbientDerivation q hq.ne' (p x) = p (D x))
    (s : Set A) (hGen : Algebra.adjoin (Q q) s = ⊤)
    (hImage : ∀ x ∈ s, p x ∈ (wideCommonRamificationRealization C q hq).range) (n : ℕ) :
    ∃ (m : ℕ), n ≤ m ∧ ∃ f : A →ₐ[Q q] P q (S m), Function.Injective f ∧
      (∀ x, wideCommonRamificationRealization (S m) q hq (f x) = p x) ∧
      (∀ x, wideCommonRamificationDerivation (S m) q hq (hStable m) (f x) = f (D x)) := by
  let w := wideCommonRamificationRealization C q hq
  let base : Q q →+* L₀ := w.toRingHom.comp (algebraMap (Q q) (P q C))
  letI : Algebra (Q q) L₀ := base.toAlgebra
  let wQ : P q C →ₐ[Q q] L₀ := { w.toRingHom with commutes' := fun _ => rfl }
  let pQ : A →ₐ[Q q] L₀ := { p.toRingHom with commutes' := hBase }
  have hAdjoin : Algebra.adjoin (Q q) s ≤ wQ.range.comap pQ :=
    Algebra.adjoin_le fun x hx => hImage x hx
  rw [hGen, top_le_iff] at hAdjoin
  let E := AlgEquiv.ofInjective wQ (wideCommonRamificationRealization_injective C q hq)
  let g := pQ.codRestrict wQ.range fun x =>
    show x ∈ wQ.range.comap pQ from hAdjoin.symm ▸ (Algebra.mem_top : x ∈ (⊤ : Subalgebra (Q q) A))
  let e := E.symm.toAlgHom.comp g
  have hPoint (x : A) : w (e x) = p x :=
    congrArg Subtype.val (E.apply_symm_apply (g x))
  have he : Function.Injective e := by
    intro x y hxy
    apply hp
    rw [← hPoint x, ← hPoint y, hxy]
  obtain ⟨m, hm, f, hf, hReal, hD⟩ := exists_actualCoverStageEmbedding hq S hSC hS hCover
    hStable D e he (fun x => by rw [hPoint x, hPoint (D x)]; exact hDiff x) n
  exact ⟨m, hm, f, hf, fun x => (hReal x).trans (hPoint x), hD⟩

/-- Agreement over the lower quotient in the formal field gives an actual
commuting square with the inclusion of the old stage. -/
theorem actualCoverStageEmbedding_over_lower
    {S T : Subalgebra R₀ WidePunctured} {q : ℕ} (hq : 0 < q) (hST : S ≤ T)
    {A B : Type} [CommRing A] [CommRing B] [Algebra (Q q) A] [Algebra (Q q) B]
    (j : A →ₐ[Q q] B) (a : A →ₐ[Q q] P q S) (b : B →ₐ[Q q] P q T)
    (hLower : ∀ x, wideCommonRamificationRealization T q hq (b (j x)) =
      wideCommonRamificationRealization S q hq (a x)) :
    b.comp j = (ramifiedRelativeSameBaseMap k₀ (q := q) (Subalgebra.inclusion hST)).comp a := by
  apply AlgHom.ext
  intro x
  apply wideCommonRamificationRealization_injective T q hq
  exact (hLower x).trans (wideCommonRamificationInclusion_realization hST q hq (a x)).symm

end

end EValuesFactorization
