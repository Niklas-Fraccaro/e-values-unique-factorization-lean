import EValuesFactorization.InverseFourierPhaseFrobenius
import OrdinaryReflectionValuation

/-! The sum of phase-block seed counts is the order of the Fourier operator. -/

noncomputable section

open Polynomial StrictEUnit
open scoped BigOperators

namespace EValuesFactorization

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- With the local Fuchs hypotheses at every root, the exact reflected
phase blocks account for the full multiplicity of the leading polynomial. -/
theorem sum_card_fourierPhaseFrobeniusSeeds (r d : ℕ) (p : Fin (r + 1) → K[X])
    (hTop : p (Fin.last r) ≠ 0)
    (hDegree : ∀ a ∈ (p (Fin.last r)).roots.toFinset, ∀ j,
      (ordinaryReflectionTuple r (fun i => (p i).comp (X + C a)) j).natDegree ≤ d)
    (hReg : ∀ a ∈ (p (Fin.last r)).roots.toFinset,
      ReciprocalRegularSingularBounds r (fun i => (p i).comp (X + C a))) :
    let b (a : K) := ordinaryReflectionTuple r (fun i => (p i).comp (X + C a))
    let m (a : K) := (b a (Fin.last r)).natTrailingDegree
    ∑ a ∈ (p (Fin.last r)).roots.toFinset,
      Fintype.card (frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r (m a) d (b a) 0)) =
      (p (Fin.last r)).natDegree := by
  classical
  let b (a : K) := ordinaryReflectionTuple r (fun i => (p i).comp (X + C a))
  let m (a : K) := (b a (Fin.last r)).natTrailingDegree
  change (∑ a ∈ (p (Fin.last r)).roots.toFinset,
    Fintype.card (frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r (m a) d (b a) 0))) = _
  calc
    _ = ∑ a ∈ (p (Fin.last r)).roots.toFinset, (p (Fin.last r)).rootMultiplicity a := by
      apply Finset.sum_congr rfl
      intro a ha
      have hLeading : (p (Fin.last r)).comp (X + C a) ≠ 0 := comp_X_add_C_eq_zero_iff.not.mpr hTop
      obtain ⟨hLeading', hReg'⟩ :=
        (ordinaryReflectionTuple_last_and_valuation_iff r (fun i => (p i).comp (X + C a))).mpr
          ⟨hLeading, hReg a ha⟩
      have hCard := card_inverseFourierPhaseFrobeniusSeeds r d (b a) (hDegree a ha) hReg' hLeading'
      change Fintype.card (frobeniusRootSeedIndex (inverseFourierPhaseEulerSymbols r (m a) d (b a) 0)) = m a at hCard
      rw [hCard]
      change (ordinaryReflectionTuple r (fun i => (p i).comp (X + C a)) (Fin.last r)).natTrailingDegree = _
      rw [ordinaryReflectionTuple_natTrailingDegree, rootMultiplicity_eq_natTrailingDegree]
    _ = (p (Fin.last r)).roots.card := by
      simp only [← count_roots]
      exact Multiset.toFinset_sum_count_eq _
    _ = _ := splits_iff_card_roots.mp (IsAlgClosed.splits _)

end EValuesFactorization
