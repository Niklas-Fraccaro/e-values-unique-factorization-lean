import EValuesFactorization.ArithmeticInfinityFrameBlocks
import EValuesFactorization.StrictFrobeniusCofinality
import EValuesFactorization.WideFrobeniusCofinality

/-! Cofinal arithmetic stages retaining an actual infinity frame. -/

noncomputable section

open StrictEUnit WideEIntegralClosed WideE LaurentPolynomial
open scoped LaurentSeries Matrix BigOperators

namespace EValuesFactorization

local notation "κ" => WideE.AlgebraicComplex
local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial κ
local notation "A" => subfieldEntireFunctionAlgebra k₀

set_option maxHeartbeats 1500000 in
/-- The strict arithmetic frames retaining an infinity solution cover every
finite collection of strict entire functions on the same origin system. -/
theorem exists_strictArithmeticFrame_finite_with_infinity
    {I : Type*} [Finite I] (f : I → ℂ → ℂ) (hf : ∀ i, IsStrictEFunction (f i)) :
    ∃ (d : ℕ) (D : Stage27ArithmeticFrame k₀ (Fin d)), 0 < d ∧
      (∀ i, Nonempty (Stage27CoveredFunction k₀ D (f i))) ∧ HasArithmeticInfinityFrame D.B := by
  classical
  letI := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ (d : ℕ) (D : Stage27ArithmeticFrame k₀ (Fin d)), 0 < d ∧
      (∀ i ∈ s, Nonempty (Stage27CoveredFunction k₀ D (f i))) ∧ HasArithmeticInfinityFrame D.B by
    obtain ⟨d, D, hd, hD, hInf⟩ := h Finset.univ
    exact ⟨d, D, hd, fun i => hD i (Finset.mem_univ _), hInf⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, stage27_trivialFrame _, Nat.one_pos, by simp, hasArithmeticInfinityFrame_zero (Fin 1)⟩
  | @insert i s _ ih =>
    obtain ⟨d, D, hd, ⟨w⟩, hD⟩ := exists_strictArithmeticFrame_with_infinity (f i) (hf i)
    obtain ⟨e, E, _, hE, hInf⟩ := ih
    let b := stage27_blockFrame D E
    let r : (Fin d ⊕ Fin e) ≃ Fin (d + e) := finSumFinEquiv
    refine ⟨d + e, stage27_reindexFrame r b, by omega, ?_,
      HasArithmeticInfinityFrame.reindex r b.B (HasArithmeticInfinityFrame.fromBlocks D.B E.B hD hInf)⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨stage27_reindexCover r b (stage27_coverInl D E w)⟩
    · obtain ⟨v⟩ := hE j hj
      exact ⟨stage27_reindexCover r b (stage27_coverInr D E v)⟩

private def broadInfinityBlockFrame {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (F : BroadArithmeticFrame n) (G : BroadArithmeticFrame m) : BroadArithmeticFrame (n ⊕ m) where
  system := Matrix.fromBlocks F.system 0 0 G.system
  residue := Matrix.fromBlocks F.residue 0 0 G.residue
  amplitudes := Matrix.fromBlocks F.amplitudes 0 0 G.amplitudes
  broad := by
    have hz : WideE.IsWideEFunction (fun _ : ℂ => (0 : ℂ)) := by
      simpa using WideE.isWideEFunction_const (0 : κ)
    intro i j
    cases i <;> cases j
    · exact F.broad _ _
    · exact hz
    · exact hz
    · exact G.broad _ _
  rational_spectrum := stage27_blockDiagonal_rational_spectrum F.residue G.residue
    F.rational_spectrum G.rational_spectrum
  frame_equation := stage27_actualEulerFrame_blockDiagonal k₀ F.system G.system F.residue G.residue
    F.amplitudes G.amplitudes F.frame_equation G.frame_equation
  invertible_at_one := stage27_blockDiagonal_det_ne_zero k₀ F.amplitudes G.amplitudes
    F.invertible_at_one G.invertible_at_one

private def broadInfinityReindexFrame {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (r : n ≃ m) (F : BroadArithmeticFrame n) : BroadArithmeticFrame m where
  system := Matrix.reindex r r F.system
  residue := Matrix.reindex r r F.residue
  amplitudes := Matrix.reindex r r F.amplitudes
  broad i j := F.broad (r.symm i) (r.symm j)
  rational_spectrum a ha := F.rational_spectrum a (by rwa [stage27_reindex_minpoly] at ha)
  frame_equation := stage27_actualEulerFrame_reindex k₀ r F.system F.residue F.amplitudes F.frame_equation
  invertible_at_one := stage27_reindex_det_ne_zero k₀ r F.amplitudes F.invertible_at_one

set_option maxHeartbeats 1800000 in
/-- Broad origin solutions and their entire functions survive the same block
assembly as their formal infinity frames. -/
theorem exists_wideArithmeticFrame_finite_with_infinity
    {I : Type*} [Finite I] (f : I → ℂ → ℂ) (hf : ∀ i, WideE.IsWideEFunction (f i)) :
    ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)) (U : Matrix (Fin d) (Fin d) A),
      0 < d ∧ Stage17ActualEulerFrameRelation k₀ F.system 0 U ∧
      (∀ i, ∃ a b : Fin d, (U a b).val.val = f i) ∧ HasArithmeticInfinityFrame F.system := by
  classical
  letI := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)) (U : Matrix (Fin d) (Fin d) A),
      0 < d ∧ Stage17ActualEulerFrameRelation k₀ F.system 0 U ∧
      (∀ i ∈ s, ∃ a b : Fin d, (U a b).val.val = f i) ∧ HasArithmeticInfinityFrame F.system by
    obtain ⟨d, F, U, hd, hU, hF, hInf⟩ := h Finset.univ
    exact ⟨d, F, U, hd, hU, fun i => hF i (Finset.mem_univ _), hInf⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨d, F, U, hd, hU, _, hInf⟩ := exists_wideArithmeticFrame_with_infinity
      (fun _ => 0) (by simpa using WideE.isWideEFunction_const (0 : κ))
    exact ⟨d, F, U, hd, hU, by simp, hInf⟩
  | @insert i s _ ih =>
    obtain ⟨d, D, U, hd, hU, ⟨a, b, hi⟩, hD⟩ := exists_wideArithmeticFrame_with_infinity (f i) (hf i)
    obtain ⟨e, E, V, _, hV, hE, hInf⟩ := ih
    let F := broadInfinityBlockFrame D E
    let r : (Fin d ⊕ Fin e) ≃ Fin (d + e) := finSumFinEquiv
    let W := Matrix.fromBlocks U 0 0 V
    have hW : Stage17ActualEulerFrameRelation k₀ F.system 0 W := by
      simpa only [Matrix.fromBlocks_zero] using stage27_actualEulerFrame_blockDiagonal k₀
        D.system E.system 0 0 U V hU hV
    have hZero : Matrix.reindex r r (0 : Matrix (Fin d ⊕ Fin e) (Fin d ⊕ Fin e) k₀) = 0 := by
      ext i j
      rfl
    refine ⟨d+e, broadInfinityReindexFrame r F, Matrix.reindex r r W, by omega, ?_, ?_,
      HasArithmeticInfinityFrame.reindex r F.system
        (HasArithmeticInfinityFrame.fromBlocks D.system E.system hD hInf)⟩
    · simpa only [hZero] using stage27_actualEulerFrame_reindex k₀ r F.system 0 W hW
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨r (.inl a), r (.inl b), by simpa [W, Matrix.reindex_apply] using hi⟩
      · obtain ⟨a', b', h⟩ := hE j hj
        exact ⟨r (.inr a'), r (.inr b'), by simpa [W, Matrix.reindex_apply] using h⟩

set_option maxHeartbeats 1800000 in
/-- The actual strict Frobenius algebras with an infinity frame are cofinal in
the strict Laurent algebra. -/
theorem exists_strictFrobeniusAlgebra_finite_with_infinity
    {I : Type} [Finite I] (u : I → strictInWideLaurent) :
    ∃ (d : ℕ) (F : Stage27ArithmeticFrame k₀ (Fin d)), 0 < d ∧
      (∀ i, (u i).val ∈ wideFrobeniusAlgebra (strictFrame_toBroad F)) ∧ HasArithmeticInfinityFrame F.B := by
  have hu (i : I) : HasStrictNumerator (u i).val.val := (u i).property
  choose f hf n hn using hu
  obtain ⟨d, F, hd, hF, hInf⟩ := exists_strictArithmeticFrame_finite_with_infinity f hf
  refine ⟨d, F, hd, fun i => ?_, hInf⟩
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

set_option maxHeartbeats 1800000 in
/-- The actual broad Frobenius algebras with an infinity frame are cofinal in
the broad Laurent algebra. -/
theorem exists_wideFrobeniusAlgebra_finite_with_infinity
    {I : Type} [Finite I] (u : I → WidePunctured) :
    ∃ (d : ℕ) (F : BroadArithmeticFrame (Fin d)), 0 < d ∧
      (∀ i, u i ∈ wideFrobeniusAlgebra F) ∧ HasArithmeticInfinityFrame F.system := by
  choose f hf n hn using fun i => (u i).property
  obtain ⟨d, F, Y, hd, hY, hentries, hInf⟩ := exists_wideArithmeticFrame_finite_with_infinity f hf
  obtain ⟨P⟩ := F.exists_ramifiedFundamental Y hY
  refine ⟨d, F, hd, fun i => ?_, hInf⟩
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

end EValuesFactorization
