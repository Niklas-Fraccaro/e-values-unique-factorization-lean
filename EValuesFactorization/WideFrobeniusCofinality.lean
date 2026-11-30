import EValuesFactorization.WidePVValueFiber
import EValuesFactorization.ValueCountability
import WideEIntegralClosed.RetainedDenominators

/-! Every finite family of broad Laurent E-functions lies in an actual
Frobenius prefactor algebra. -/

namespace EValuesFactorization

open WideE StrictEUnit WideEIntegralClosed LaurentPolynomial
open scoped WideE Matrix

local notation "R₀" => LaurentPolynomial WideE.AlgebraicComplex
local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
/-- Broad frame existence covers finite families in the actual Laurent algebra. -/
theorem exists_wideFrobeniusAlgebra_for_finite_family
    {I : Type} [Finite I] (u : I → WidePunctured) :
    ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)), ∀ i, u i ∈ wideFrobeniusAlgebra F := by
  choose f hf n hn using fun i => (u i).property
  obtain ⟨d, F, Y, hY, hentries⟩ := broadArithmeticFrameExistence f hf
  obtain ⟨P⟩ := F.exists_ramifiedFundamental Y hY
  refine ⟨d, F, fun i => ?_⟩
  obtain ⟨a, b, hab⟩ := hentries i
  have hformal :
      wideRamifiedTaylor P.degree P.positive (restrictWide (hf i)) =
        stage17_formalFrame k₀ P.degree P.positive Y a b := by
    rw [wideRamifiedTaylor_restrictWide]
    change stage17_ramifiedEntireFormalAlgHom k₀ P.degree P.positive _ =
      stage17_ramifiedEntireFormalAlgHom k₀ P.degree P.positive (Y a b)
    congr 1
    exact Subtype.ext (Subtype.ext hab.symm)
  have hmem : restrictWide (hf i) ∈ wideFrobeniusAlgebra F :=
    mem_wideFrobeniusAlgebra_of_ramifiedTaylor_mem P _ (hformal.symm ▸ P.solution_mem_candidate a b)
  have hLaurent : u i = (T (-(n i : ℤ)) : R₀) • restrictWide (hf i) := by
    apply Subtype.ext
    funext z
    change (u i).val z = puncturedEvaluation z ((T (-(n i : ℤ)) : R₀) • restrictWide (hf i))
    rw [hn i z, puncturedEvaluation_smul, eval₂_T, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_natCast, Units.val_pow_eq_pow_val, puncturedEvaluation_apply,
      restrictWide_apply, div_eq_mul_inv, mul_comm]
  rw [hLaurent]
  exact (wideFrobeniusAlgebra F).smul_mem hmem _

private theorem exists_larger_wideFrobeniusAlgebra {d : ℕ} (F : BroadArithmeticFrame (Fin d))
    (u : WidePunctured) :
    ∃ (e : ℕ) (G : BroadArithmeticFrame (Fin e)),
      wideFrobeniusAlgebra F ≤ wideFrobeniusAlgebra G ∧ u ∈ wideFrobeniusAlgebra G := by
  classical
  obtain ⟨s, hs⟩ := wideFrobeniusAlgebra_fg F
  let t : Finset WidePunctured := insert u s
  obtain ⟨e, G, hG⟩ := exists_wideFrobeniusAlgebra_for_finite_family (fun v : t => v.val)
  refine ⟨e, G, ?_, hG ⟨u, Finset.mem_insert_self _ _⟩⟩
  rw [← hs]
  apply Algebra.adjoin_le
  exact fun v hv => hG ⟨v, Finset.mem_insert_of_mem hv⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1600000 in
/-- An increasing sequence of actual broad Frobenius algebras exhausts the
Laurent E-functions. -/
theorem exists_wideFrobeniusTower :
    ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n))),
      Monotone (fun n => wideFrobeniusAlgebra (F n)) ∧
      ∀ u : WidePunctured, ∃ n, u ∈ wideFrobeniusAlgebra (F n) := by
  letI : Countable WidePunctured := widePunctured_countable
  obtain ⟨f, hf⟩ := exists_surjective_nat WidePunctured
  obtain ⟨d, F, hF⟩ := exists_wideFrobeniusAlgebra_for_finite_family (fun _ : Unit => f 0)
  let Pack := Σ d : ℕ, BroadArithmeticFrame (Fin d)
  have hnext (n : ℕ) (U : Pack) :
      ∃ V : Pack, wideFrobeniusAlgebra U.2 ≤ wideFrobeniusAlgebra V.2 ∧
        f (n + 1) ∈ wideFrobeniusAlgebra V.2 := by
    obtain ⟨e, G, hG, hmem⟩ := exists_larger_wideFrobeniusAlgebra U.2 (f (n + 1))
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

end EValuesFactorization
