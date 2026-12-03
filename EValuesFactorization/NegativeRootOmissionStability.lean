import EValuesFactorization.PrincipalSimpleRootCoordinate

/-! The opposite simple direction preserves the sum of omitted negative roots. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C

set_option maxHeartbeats 1300000 in
/-- Bracketing with a positive simple direction preserves the sum of all
negative root spaces except its opposite simple space. -/
theorem lie_mem_negativeRootSpan_omitting (b : (Φ).Base) (i : b.support)
    (r : C.root) (hr : (Φ).root r = -(Φ).root i.val)
    (e : L) (he : e ∈ rootVectorSpace i.val) (v : L)
    (hv : v ∈ ⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val) :
    ⁅e, v⁆ ∈ ⨆ j : {j : C.root // j ≠ r ∧ -(Φ).root j ∈ AddSubmonoid.closure ((Φ).root '' b.support)},
      rootVectorSpace j.val := by
  classical
  let P := AddSubmonoid.closure ((Φ).root '' b.support)
  let J := {j : C.root // j ≠ r ∧ -(Φ).root j ∈ P}
  let V := ⨆ j : J, rootVectorSpace j.val
  let α := (Φ).root i.val
  change ⁅e, v⁆ ∈ V
  refine Submodule.iSup_induction (motive := fun v => ⁅e, v⁆ ∈ V)
    (fun j : J => rootVectorSpace j.val) hv ?_ ?_ ?_
  · intro j u hu
    by_cases hLie : ⁅e, u⁆ = 0
    · rw [hLie]
      exact V.zero_mem
    let β := (Φ).root j.val
    let χ := α + β
    have hχ : χ ≠ 0 := by
      intro hz
      have hNeg : β = -α := eq_neg_of_add_eq_zero_right hz
      exact j.prop.1 ((Φ).root.injective (hNeg.trans hr.symm))
    have hMem : ⁅e, u⁆ ∈ rootSpace C (χ : C → k) :=
      lie_mem_genWeightSpace_of_mem_genWeightSpace he hu
    have hNonbot : rootSpace C (χ : C → k) ≠ ⊥ := by
      intro hz
      exact hLie ((LieSubmodule.mem_bot ⁅e, u⁆).mp (hz ▸ hMem))
    let a : Weight k C L := ⟨χ, hNonbot⟩
    have ha : a.IsNonZero := fun hz => hχ (LinearMap.ext fun z => congrFun hz z)
    let q : C.root := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hq : (Φ).root q = χ := by
      ext z
      rfl
    have hQneg : -(Φ).root q ∈ P := by
      apply (b.root_mem_or_neg_mem q).resolve_left
      intro hqPos
      have hSum : (Φ).root q + (-β) = α := by rw [hq]; dsimp only [χ]; abel
      rcases eq_zero_or_eq_zero_of_add_eq_simpleRoot b i hqPos j.prop.2 hSum with hz | hz
      · exact (Φ).ne_zero q hz
      · exact (Φ).ne_zero j.val (neg_eq_zero.mp hz)
    have hqr : q ≠ r := by
      intro hEq
      have hDouble : β = (2 : ℕ) • (-α) := by
        have hSum : α + β = -α := hq.symm.trans (hEq ▸ hr)
        rw [← eq_sub_iff_add_eq'] at hSum
        rw [hSum, two_nsmul]
        abel
      have hW : (j.val.val : C → k) = (2 : ℕ) • ((r.val : Weight k C L) : C → k) := by
        have hEq : β = (2 : ℕ) • (Φ).root r := hr.symm ▸ hDouble
        ext z
        exact DFunLike.congr_fun hEq z
      have hrNonzero : r.val.IsNonZero := (Finset.mem_filter.mp r.prop).2
      have hSpace : rootSpace C (j.val.val : C → k) = ⊥ := by
        rw [hW]
        exact rootSpace_two_smul r.val hrNonzero
      exact j.val.val.genWeightSpace_ne_bot' hSpace
    have hRoot : ⁅e, u⁆ ∈ rootVectorSpace q := by
      change ⁅e, u⁆ ∈ rootSpace C ((Φ).root q : C → k)
      rwa [hq]
    exact le_iSup (fun j : J => rootVectorSpace j.val) ⟨q, hqr, hQneg⟩ hRoot
  · change ⁅e, (0 : L)⁆ ∈ V
    rw [lie_zero]
    exact V.zero_mem
  · intro u y hu hy
    change ⁅e, u + y⁆ ∈ V
    rw [lie_add]
    exact V.add_mem hu hy

end

end EValuesFactorization
