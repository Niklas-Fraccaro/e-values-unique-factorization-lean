import EValuesFactorization.ArithmeticInfinityCofinality
import EValuesFactorization.ActualValueAlgebras

/-! Monotone actual numerical towers with a formal infinity frame at every stage. -/

noncomputable section

open StrictEUnit WideEIntegralClosed WideE
open scoped WideE Matrix

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial κ
local notation "A₀" => subfieldEntireFunctionAlgebra k₀

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

private theorem infinityTower_of_finiteSelection
    {U : Type} [Countable U] [Nonempty U] {Frame : ℕ → Type}
    (value : U → WidePunctured)
    (stage : ∀ {d : ℕ}, Frame d → Subalgebra R₀ WidePunctured)
    (hasInfinity : ∀ {d : ℕ}, Frame d → Prop)
    (hFg : ∀ {d : ℕ} (F : Frame d), (stage F).FG)
    (hLift : ∀ {d : ℕ} (F : Frame d) {x : WidePunctured}, x ∈ stage F → ∃ u, value u = x)
    (hFinite : ∀ {I : Type} [Finite I] (u : I → U), ∃ (d : ℕ) (F : Frame d),
      0 < d ∧ (∀ i, value (u i) ∈ stage F) ∧ hasInfinity F) :
    ∃ (d : ℕ → ℕ) (F : ∀ n, Frame (d n)),
      (∀ n, 0 < d n) ∧ (∀ n, hasInfinity (F n)) ∧ Monotone (fun n => stage (F n)) ∧
      ∀ u, ∃ n, value u ∈ stage (F n) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat U
  obtain ⟨d, F, hd, hF, hInf⟩ := hFinite (fun _ : Unit => f 0)
  let Pack := Σ e : ℕ, {G : Frame e // 0 < e ∧ hasInfinity G}
  have hNext (n : ℕ) (S : Pack) : ∃ T : Pack,
      stage S.2.val ≤ stage T.2.val ∧ value (f (n + 1)) ∈ stage T.2.val := by
    obtain ⟨s, hs⟩ := hFg S.2.val
    have hMembers (x : s) : ∃ u, value u = x.val :=
      hLift S.2.val (hs ▸ Algebra.subset_adjoin x.property)
    choose u hu using hMembers
    let v : Option ↥s → U
      | none => f (n + 1)
      | some x => u x
    obtain ⟨e, G, he, hG, hInfG⟩ := hFinite v
    refine ⟨⟨e, ⟨G, he, hInfG⟩⟩, ?_, hG none⟩
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    have hEq : value (u ⟨x, hx⟩) = x := hu ⟨x, hx⟩
    change x ∈ stage G
    exact hEq ▸ hG (some ⟨x, hx⟩)
  let T : ℕ → Pack := Nat.rec ⟨d, ⟨F, hd, hInf⟩⟩ fun n S => (hNext n S).choose
  refine ⟨fun n => (T n).1, fun n => (T n).2.val, fun n => (T n).2.property.1,
    fun n => (T n).2.property.2, ?_, ?_⟩
  · exact monotone_nat_of_le_succ fun n => (hNext n (T n)).choose_spec.1
  · intro u
    obtain ⟨n, rfl⟩ := hf u
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact hF ()
    | succ n => exact (hNext n (T n)).choose_spec.2

/-- Every broad Laurent E-function lies in one stage of a monotone tower of
positive-rank arithmetic frames carrying actual formal infinity frames. -/
theorem exists_wideFrobeniusTower_with_infinity :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n))),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).system) ∧
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      ∀ u : WidePunctured, ∃ n, u ∈ wideFrobeniusAlgebra (F n) := by
  letI : Countable WidePunctured := widePunctured_countable
  exact infinityTower_of_finiteSelection (Frame := fun d => BroadArithmeticFrame (Fin d))
    id (fun {_} F => wideFrobeniusAlgebra F)
    (fun {_} F => HasArithmeticInfinityFrame F.system) (fun {_} F => wideFrobeniusAlgebra_fg F)
    (fun {_} _ {x} _ => ⟨x, rfl⟩) exists_wideFrobeniusAlgebra_finite_with_infinity

/-- Every strict Laurent E-function lies in one stage of a monotone tower of
positive-rank strict arithmetic frames carrying actual formal infinity frames. -/
theorem exists_strictFrobeniusTower_with_infinity :
    ∃ (d : ℕ → ℕ) (F : ∀ n, Stage27ArithmeticFrame k₀ (Fin (d n))),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).B) ∧
      Monotone (fun n => wideFrobeniusAlgebra (strictFrame_toBroad (F n))) ∧
      ∀ u : strictInWideLaurent, ∃ n, u.val ∈ wideFrobeniusAlgebra (strictFrame_toBroad (F n)) := by
  letI : Countable WidePunctured := widePunctured_countable
  exact infinityTower_of_finiteSelection (Frame := fun d => Stage27ArithmeticFrame k₀ (Fin d))
    (fun u : strictInWideLaurent => u.val)
    (fun {_} F => wideFrobeniusAlgebra (strictFrame_toBroad F))
    (fun {_} F => HasArithmeticInfinityFrame F.B) (fun {_} F => wideFrobeniusAlgebra_fg (strictFrame_toBroad F))
    (fun {_} F {x} hx => ⟨⟨x, strictFrame_algebra_le_strictInWide F hx⟩, rfl⟩)
    exists_strictFrobeniusAlgebra_finite_with_infinity

private theorem infinityTower_zeroFrameRelation (d : ℕ) (F : BroadArithmeticFrame (Fin d)) :
    Stage17ActualEulerFrameRelation k₀ F.system 0 (0 : Matrix (Fin d) (Fin d) A₀) := by
  intro z i j
  have hzero (a b : Fin d) : ((0 : Matrix (Fin d) (Fin d) A₀) a b).val.val = (0 : ℂ → ℂ) := rfl
  simp [hzero]

/-- One marked broad tower supplies both numerical and Laurent coverage,
with an actual infinity frame for each selected origin frame. -/
theorem exists_wideNumericalFrobeniusTower_with_infinity_and_coverage :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).system) ∧
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ wideNumericalValueAlgebra) ∧
      (∀ a : wideNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      (∀ a : κ, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideFrobeniusAlgebra (F n) ≤ (⊤ : Subalgebra R₀ WidePunctured)) ∧
      ∀ a : (⊤ : Subalgebra R₀ WidePunctured), ∃ n, (a : WidePunctured) ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, F, hd, hInf, hmono, hcover⟩ := exists_wideFrobeniusTower_with_infinity
  let P n := Classical.choice ((F n).exists_ramifiedFundamental 0 (infinityTower_zeroFrameRelation (d n) (F n)))
  refine ⟨d, F, P, hd, hInf, hmono, fun n => wideStageValues_le (wideFrobeniusAlgebra (F n)), ?_, ?_,
    fun _ => le_top, fun a => hcover a.val⟩
  · intro a
    obtain ⟨f, hf⟩ := wideLaurentEvaluation_surjective (show WideE.valueSubring from a)
    obtain ⟨n, hn⟩ := hcover f
    exact ⟨n, f, hn, congrArg Subtype.val hf⟩
  · intro a
    obtain ⟨m, hm⟩ := hcover (wideLaurentExponential a)
    obtain ⟨n, hn⟩ := hcover (wideLaurentExponential (-a))
    exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

/-- One marked strict tower supplies both numerical and Laurent coverage,
with an actual infinity frame for each selected origin frame. -/
theorem exists_strictNumericalFrobeniusTower_with_infinity_and_coverage :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).system) ∧
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ strictNumericalValueAlgebra) ∧
      (∀ a : strictNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      (∀ a : κ, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideFrobeniusAlgebra (F n) ≤ strictInWideLaurent) ∧
      ∀ a : strictInWideLaurent, ∃ n, a.val ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, S, hd, hInf, hmono, hcover⟩ := exists_strictFrobeniusTower_with_infinity
  let F n := strictFrame_toBroad (S n)
  let P n := Classical.choice ((F n).exists_ramifiedFundamental 0 (infinityTower_zeroFrameRelation (d n) (F n)))
  refine ⟨d, F, P, hd, hInf, hmono, ?_, ?_, ?_, fun n => strictFrame_algebra_le_strictInWide (S n), hcover⟩
  · intro n x hx
    have hx' : x ∈ Set.range (fun u => (widePVFiberEmbedding (P n) u : ℂ)) := by
      rw [widePVFiberEmbedding_range (P n)]
      exact hx
    obtain ⟨u, rfl⟩ := hx'
    exact (strictPVFiberEmbedding (P n) u).property
  · intro a
    obtain ⟨f, hf, heval⟩ := (strictEValue_iff_at_one _).mp a.property
    let u : strictInWideLaurent := ⟨restrictWide (isWideEFunction_of_strict hf),
      ⟨f, hf, 0, fun z => by simp⟩⟩
    obtain ⟨n, hn⟩ := hcover u
    exact ⟨n, u.val, hn, heval⟩
  · intro a
    let f : strictInWideLaurent := ⟨wideLaurentExponential a, wideLaurentExponential_hasStrictNumerator a⟩
    let g : strictInWideLaurent := ⟨wideLaurentExponential (-a), wideLaurentExponential_hasStrictNumerator (-a)⟩
    obtain ⟨m, hm⟩ := hcover f
    obtain ⟨n, hn⟩ := hcover g
    exact ⟨max m n, hmono (le_max_left _ _) hm, hmono (le_max_right _ _) hn⟩

/-- The literal broad numerical stages, their original evaluation embeddings,
and their formal infinity frames. -/
theorem exists_wideNumericalFrobeniusTower_with_infinity :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).system) ∧
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ wideNumericalValueAlgebra) ∧
      (∀ a : wideNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∀ a : κ, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, F, P, hd, hInf, hmono, hsub, hcover, hphase, _, _⟩ :=
    exists_wideNumericalFrobeniusTower_with_infinity_and_coverage
  exact ⟨d, F, P, hd, hInf, hmono, hsub, hcover, hphase⟩

/-- The literal strict numerical stages, their original evaluation embeddings,
and their formal infinity frames. -/
theorem exists_strictNumericalFrobeniusTower_with_infinity :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
      (_P : ∀ n, RamifiedFundamental (F n) 0),
      (∀ n, 0 < d n) ∧ (∀ n, HasArithmeticInfinityFrame (F n).system) ∧
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      (∀ n, wideStageValues (wideFrobeniusAlgebra (F n)) ≤ strictNumericalValueAlgebra) ∧
      (∀ a : strictNumericalValueAlgebra, ∃ n, (a : ℂ) ∈ wideStageValues (wideFrobeniusAlgebra (F n))) ∧
      ∀ a : κ, ∃ n, wideLaurentExponential a ∈ wideFrobeniusAlgebra (F n) ∧
        wideLaurentExponential (-a) ∈ wideFrobeniusAlgebra (F n) := by
  obtain ⟨d, F, P, hd, hInf, hmono, hsub, hcover, hphase, _, _⟩ :=
    exists_strictNumericalFrobeniusTower_with_infinity_and_coverage
  exact ⟨d, F, P, hd, hInf, hmono, hsub, hcover, hphase⟩

end EValuesFactorization
