import EValuesFactorization.GalochkinDenominatorAssembly

/-! Combining the place-wise Dwork--Robba bound with the integer denominator
assembly, preserving the bound above each place. -/

noncomputable section

open Filter
open scoped Asymptotics

namespace EValuesFactorization

variable {ι : Type*} [DecidableEq ι]

/-- Sum of the costs of the supplied places over a rational prime. -/
def groupedPlaceLogCost (s : Finset ι) (primeOf : ι → ℕ) (cost : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ v ∈ s.filter (fun v => primeOf v = p), cost v

theorem sum_groupedPlaceLogCost (s : Finset ι) (P : Finset ℕ) (primeOf : ι → ℕ) (cost : ι → ℝ)
    (hComplete : ∀ v ∈ s, primeOf v ∈ P) :
    (∑ p ∈ P, groupedPlaceLogCost s primeOf cost p) = ∑ v ∈ s, cost v := by
  let fiber (p : ℕ) := s.filter (fun v => primeOf v = p)
  have hDisjoint : (↑P : Set ℕ).PairwiseDisjoint fiber := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun v hp hq => hpq ?_
    exact ((Finset.mem_filter.mp hp).2).symm.trans (Finset.mem_filter.mp hq).2
  have hUnion : P.biUnion fiber = s := by
    ext v
    constructor
    · intro hv
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hp).1
    · intro hv
      exact Finset.mem_biUnion.mpr ⟨primeOf v, hComplete v hv, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  simp only [groupedPlaceLogCost]
  change (∑ p ∈ P, ∑ v ∈ fiber p, cost v) = _
  rw [← Finset.sum_biUnion hDisjoint, hUnion]

variable (fiber : ℕ → Finset ι) (primeOf : ι → ℕ) (exceptional : Finset ι)
  (cost : ℕ → ι → ℝ)

/-- The prime product for the contributing places through degree `n`.
Place costs are in units where `log p` is the cost of one power of `p`. -/
def roundedPlaceDenominator (n : ℕ) : ℕ :=
  roundedPrimeDenominator (rationalPrimesUpTo n ∪ exceptional.image primeOf)
    (groupedPlaceLogCost (finitePlacesUpTo fiber n ∪ exceptional) primeOf (cost n))

variable (hFiber : ∀ p v, v ∈ fiber p → primeOf v = p)
  (hPrime : ∀ v ∈ exceptional, (primeOf v).Prime)

include hFiber in
private theorem mem_primeSet_of_place (n : ℕ) {v : ι} (hv : v ∈ finitePlacesUpTo fiber n ∪ exceptional) :
    primeOf v ∈ rationalPrimesUpTo n ∪ exceptional.image primeOf := by
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨p, hp, hv⟩ := Finset.mem_biUnion.mp hv
    exact Or.inl (hFiber p v hv ▸ hp)
  · exact Or.inr (Finset.mem_image_of_mem primeOf hv)

omit [DecidableEq ι] in
include hPrime in
private theorem prime_of_mem_denominatorPrimeSet (n p : ℕ)
    (hp : p ∈ rationalPrimesUpTo n ∪ exceptional.image primeOf) : p.Prime := by
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (Finset.mem_filter.mp hp).2
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact hPrime v hv

include hPrime in
theorem roundedPlaceDenominator_pos (n : ℕ) :
    0 < roundedPlaceDenominator fiber primeOf exceptional cost n :=
  roundedPrimeDenominator_pos _ _ (prime_of_mem_denominatorPrimeSet primeOf exceptional hPrime n)

include hFiber hPrime in
/-- The constructed rational integer covers each contributing place. -/
theorem localCost_le_roundedPlaceDenominator_factorization (hCost : ∀ n v, 0 ≤ cost n v)
    (n : ℕ) {v : ι} (hv : v ∈ finitePlacesUpTo fiber n ∪ exceptional) :
    cost n v ≤ ((roundedPlaceDenominator fiber primeOf exceptional cost n).factorization
      (primeOf v) : ℝ) * Real.log (primeOf v : ℝ) := by
  have hp := mem_primeSet_of_place fiber primeOf exceptional hFiber n hv
  have hIn : v ∈ (finitePlacesUpTo fiber n ∪ exceptional).filter (fun u => primeOf u = primeOf v) :=
    Finset.mem_filter.mpr ⟨hv, rfl⟩
  let primeCost := groupedPlaceLogCost (finitePlacesUpTo fiber n ∪ exceptional) primeOf (cost n)
  have hSum : cost n v ≤ primeCost (primeOf v) :=
    Finset.single_le_sum (fun u _ => hCost n u) hIn
  exact hSum.trans (cost_le_roundedPrimeDenominator_factorization primeCost
    (prime_of_mem_denominatorPrimeSet primeOf exceptional hPrime n) hp)

include hFiber in
/-- The prime product covers every place once the omitted places are known
to have zero cost. -/
theorem localCost_le_roundedPlaceDenominator_factorization_of_vanishing
    (hAllPrime : ∀ v, (primeOf v).Prime) (hCost : ∀ n v, 0 ≤ cost n v)
    (hVanish : ∀ n v, v ∉ finitePlacesUpTo fiber n ∪ exceptional → cost n v = 0)
    (n : ℕ) (v : ι) :
    cost n v ≤ ((roundedPlaceDenominator fiber primeOf exceptional cost n).factorization
      (primeOf v) : ℝ) * Real.log (primeOf v : ℝ) := by
  by_cases hv : v ∈ finitePlacesUpTo fiber n ∪ exceptional
  · exact localCost_le_roundedPlaceDenominator_factorization fiber primeOf exceptional cost hFiber
      (fun v _ => hAllPrime v) hCost n hv
  · rw [hVanish n v hv]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

include hFiber hPrime in
/-- Local Dwork--Robba cost bounds yield the strict or broad growth of an
integer that covers all declared local costs. The local bounds themselves
are explicit hypotheses. -/
theorem roundedPlaceDenominator_growth_of_dworkRobba
    (w : ι → ℝ) (W : ℝ) (hW : 0 ≤ W) (hWeights : ∀ p, (∑ v ∈ fiber p, w v) ≤ W)
    (κ : ℝ) (hκ : 0 ≤ κ) (badRate defect : ι → ℝ)
    (hCost : ∀ n v, 0 ≤ cost n v) (hDefect : ∀ v, 0 ≤ defect v) (hw : ∀ v, 0 ≤ w v)
    (hLocal : ∀ n v, v ∉ exceptional →
      cost n v ≤ (n : ℝ) * defect v + κ * (w v * dworkRobbaPrimeLogCorrection (primeOf v) n))
    (hBad : ∀ n v, v ∈ exceptional → cost n v ≤ (n : ℝ) * badRate v) :
    let d := roundedPlaceDenominator fiber primeOf exceptional cost
    let budget (n : ℕ) := ∑ v ∈ finitePlacesUpTo fiber n, defect v
    ((∃ B, ∀ n, budget n ≤ B) → ∃ B : ℝ, 1 ≤ B ∧ ∀ n, (d n : ℝ) ≤ B ^ n) ∧
      ((budget =o[atTop] fun n => Real.log (n : ℝ)) →
        (fun n => Real.log (d n : ℝ)) =o[atTop] fun n => (n : ℝ) * Real.log (n : ℝ)) := by
  let C := κ * W * Real.log 16 + ∑ v ∈ exceptional, badRate v
  apply roundedPrimeDenominator_growth_of_defectBudget (C := C)
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact hPrime v hv
  · intro n p
    exact Finset.sum_nonneg fun v _ => hCost n v
  · intro n
    rw [sum_groupedPlaceLogCost _ _ _ _ (fun _ hv => mem_primeSet_of_place fiber primeOf exceptional
      hFiber n hv)]
    have h := sum_localCost_le_of_dworkRobba fiber primeOf hFiber w W hW hWeights κ hκ exceptional
      badRate defect cost hDefect hw hLocal hBad n
    convert h using 1
    simp only [C, add_assoc]

end EValuesFactorization
