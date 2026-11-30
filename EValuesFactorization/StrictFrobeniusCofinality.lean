import EValuesFactorization.StrictFrobeniusAlgebra
import EValuesFactorization.StrictFiniteFrames
import EValuesFactorization.ValueCountability
import EValuesFactorization.WidePVValueFiber
import WideEIntegralClosed.ArithmeticRealization

/-! Realization of an actual strict solution in its strict Laurent prefactor stage. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped BigOperators Matrix WideE

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem strictFrame_component_mem (F : Stage27ArithmeticFrame k₀ ι) {f : ℂ → ℂ}
    (hf : IsWideEFunction f) (w : Stage27CoveredFunction k₀ F f) :
    restrictWide hf ∈ wideFrobeniusAlgebra (strictFrame_toBroad F) := by
  let G := strictFrame_toBroad F
  let Y : Matrix ι ι (subfieldEntireFunctionAlgebra k₀) :=
    fun i _ => arithmeticRealization ⟨w.v i, isWideEFunction_of_strict (w.strict i)⟩
  have hY : Stage17ActualEulerFrameRelation k₀ G.system 0 Y := by
    intro z i j
    simpa [Y, G, strictFrame_toBroad] using w.solution z i
  obtain ⟨P⟩ := G.exists_ramifiedFundamental Y hY
  apply mem_wideFrobeniusAlgebra_of_ramifiedTaylor_mem P
  have he : wideRamifiedTaylor P.degree P.positive (restrictWide hf) =
      stage17_formalFrame k₀ P.degree P.positive Y w.component w.component := by
    rw [wideRamifiedTaylor_restrictWide]
    change stage17_ramifiedEntireFormalAlgHom k₀ P.degree P.positive _ =
      stage17_ramifiedEntireFormalAlgHom k₀ P.degree P.positive (Y w.component w.component)
    congr 1
    exact Subtype.ext (Subtype.ext w.component_eq.symm)
  rw [he]
  exact P.solution_mem_candidate w.component w.component

/-- Every finite family of actual Laurent strict E-functions lies in one
strict Frobenius prefactor stage. -/
theorem exists_strictFrobeniusAlgebra_for_finite_family
    {I : Type} [Finite I] (u : I → strictInWideLaurent) :
    ∃ (d : ℕ) (F : Stage27ArithmeticFrame k₀ (Fin d)),
      ∀ i, (u i).val ∈ wideFrobeniusAlgebra (strictFrame_toBroad F) := by
  have hu (i : I) : HasStrictNumerator (u i).val.val := (u i).property
  choose f hf n hn using hu
  obtain ⟨d, F, hF⟩ := exists_strictArithmeticFrame_finite f hf
  refine ⟨d, F, fun i => ?_⟩
  obtain ⟨w⟩ := hF i
  have hw : IsWideEFunction (f i) := isWideEFunction_of_strict (hf i)
  have hmem := strictFrame_component_mem F hw w
  have he : (u i).val = (T (-(n i : ℤ)) : R₀) • restrictWide hw := by
    apply Subtype.ext
    funext z
    change (u i).val.val z = puncturedEvaluation z ((T (-(n i : ℤ)) : R₀) • restrictWide hw)
    rw [hn i z, puncturedEvaluation_smul, eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_natCast, Units.val_pow_eq_pow_val, puncturedEvaluation_apply,
      restrictWide_apply, div_eq_mul_inv, mul_comm]
  rw [he]
  exact (wideFrobeniusAlgebra (strictFrame_toBroad F)).smul_mem hmem _

private theorem exists_larger_strictFrobeniusAlgebra {d : ℕ} (F : Stage27ArithmeticFrame k₀ (Fin d))
    (u : strictInWideLaurent) : ∃ (e : ℕ) (G : Stage27ArithmeticFrame k₀ (Fin e)),
      wideFrobeniusAlgebra (strictFrame_toBroad F) ≤ wideFrobeniusAlgebra (strictFrame_toBroad G) ∧
        u.val ∈ wideFrobeniusAlgebra (strictFrame_toBroad G) := by
  obtain ⟨s, hs⟩ := wideFrobeniusAlgebra_fg (strictFrame_toBroad F)
  let v : Option ↥s → strictInWideLaurent
    | none => u
    | some x => ⟨x.val, strictFrame_algebra_le_strictInWide F (hs ▸ Algebra.subset_adjoin x.property)⟩
  obtain ⟨e, G, hG⟩ := exists_strictFrobeniusAlgebra_for_finite_family v
  refine ⟨e, G, ?_, hG none⟩
  rw [← hs]
  exact Algebra.adjoin_le (fun x hx => hG (some ⟨x, hx⟩))

/-- An increasing sequence of actual strict Frobenius algebras exhausts the
strict Laurent E-functions. -/
theorem exists_strictFrobeniusTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, Stage27ArithmeticFrame k₀ (Fin (d n))),
      Monotone (fun n => wideFrobeniusAlgebra (strictFrame_toBroad (F n))) ∧
      ∀ u : strictInWideLaurent, ∃ n, u.val ∈ wideFrobeniusAlgebra (strictFrame_toBroad (F n)) := by
  letI : Countable WidePunctured := widePunctured_countable
  obtain ⟨f, hf⟩ := exists_surjective_nat strictInWideLaurent
  obtain ⟨d, F, hF⟩ := exists_strictFrobeniusAlgebra_for_finite_family (fun _ : Unit => f 0)
  let Pack := Σ e : ℕ, Stage27ArithmeticFrame k₀ (Fin e)
  have hnext (n : ℕ) (U : Pack) : ∃ V : Pack,
      wideFrobeniusAlgebra (strictFrame_toBroad U.2) ≤ wideFrobeniusAlgebra (strictFrame_toBroad V.2) ∧
        (f (n + 1)).val ∈ wideFrobeniusAlgebra (strictFrame_toBroad V.2) := by
    obtain ⟨e, G, hG, hmem⟩ := exists_larger_strictFrobeniusAlgebra U.2 (f (n + 1))
    exact ⟨⟨e, G⟩, hG, hmem⟩
  let T : ℕ → Pack := Nat.rec ⟨d, F⟩ fun n U => (hnext n U).choose
  refine ⟨fun n => (T n).1, fun n => (T n).2, ?_, ?_⟩
  · exact monotone_nat_of_le_succ fun n => (hnext n (T n)).choose_spec.1
  · intro u
    obtain ⟨n, rfl⟩ := hf u
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact hF ()
    | succ n => exact (hnext n (T n)).choose_spec.2

variable {F : Stage27ArithmeticFrame k₀ ι}
  {Y : Matrix ι ι (subfieldEntireFunctionAlgebra k₀)}

local instance strictPVFiberCandidateRing (P : RamifiedFundamental (strictFrame_toBroad F) Y) :
    CommRing P.candidate := P.candidate.toCommRing

/-- The ordinary PV fiber of a strict arithmetic frame embeds in the actual
strict value ring. -/
def strictPVFiberEmbedding (P : RamifiedFundamental (strictFrame_toBroad F) Y) :
    P.candidate ⧸ widePVFiberIdeal P →+* StrictEUnit.strictEValueSubring := by
  let g := WideE.valueSubring.subtype.comp (widePVFiberEmbedding P)
  refine g.codRestrict _ fun x => ?_
  let S := wideFrobeniusAlgebra (strictFrame_toBroad F)
  let hS := wideFrobeniusAlgebra_stable (strictFrame_toBroad F)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := wideStageFiberIdeal S) (widePVFiberEquiv P x)
  change (wideStageFiberEmbedding S hS (widePVFiberEquiv P x)).val ∈ StrictEUnit.strictEValueSubring
  rw [← hs]
  let a : StrictPunctured := ⟨s.val.val, strictFrame_algebra_le_strictInWide F s.property⟩
  change (strictLaurentEvaluation a).val ∈ StrictEUnit.strictEValueSubring
  exact (strictLaurentEvaluation a).property

theorem strictPVFiberEmbedding_injective (P : RamifiedFundamental (strictFrame_toBroad F) Y) :
    Function.Injective (strictPVFiberEmbedding P) := by
  intro x y h
  apply widePVFiberEmbedding_injective P
  apply Subtype.ext
  exact congrArg (fun a : StrictEUnit.strictEValueSubring => (a : ℂ)) h

end

end EValuesFactorization
