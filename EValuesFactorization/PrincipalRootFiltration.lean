import EValuesFactorization.PrincipalRootHeights
import WideE.KostantSl2Filtration
import Mathlib.Algebra.DirectSum.Decomposition

/-! The negative principal filtration is the span of the negative root spaces. -/

namespace EValuesFactorization

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule WideE

private theorem directSum_disjoint_iSup_of_disjoint_indices
    {k L ν : Type*} [Field k] [AddCommGroup L] [Module k L] [DecidableEq ν]
    (V : ν → Submodule k L) [DirectSum.Decomposition V]
    (p q : ν → Prop) (h : ∀ i, p i → ¬q i) :
    Disjoint (⨆ i : {i // p i}, V i.val) (⨆ i : {i // q i}, V i.val) := by
  let d := DirectSum.decomposeLinearEquiv V
  have hProj (s : ν → Prop) (i : ν) (hi : ¬s i) {x : L} (hx : x ∈ ⨆ j : {j // s j}, V j.val) :
      ((d x i : V i) : L) = 0 := by
    refine Submodule.iSup_induction (motive := fun v => ((d v i : V i) : L) = 0)
      (fun j : {j // s j} => V j.val) hx ?_ ?_ ?_
    · intro j v hv
      exact DirectSum.decompose_of_mem_ne V hv (fun he => hi (he ▸ j.prop))
    · simp [d]
    · intro u v hu hv
      rw [map_add, DFinsupp.add_apply, Submodule.coe_add, hu, hv, add_zero]
  rw [Submodule.disjoint_def]
  intro x hx hy
  apply d.injective
  ext i
  rw [map_zero, DFinsupp.zero_apply, Submodule.coe_zero]
  by_cases hp : p i
  · exact hProj q i (h i hp) hy
  · exact hProj p i hp hx

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [IsKilling k L] [FiniteDimensional k L]
  {C : LieSubalgebra k L} [C.IsCartanSubalgebra] [IsTriangularizable k C L]

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C

private def cartanRootSubmodule (i : C.root) : Submodule k L :=
  (rootSpace C (((Φ).root i : C →ₗ[k] k) : C → k)).toSubmodule

local notation "R" => cartanRootSubmodule

set_option maxHeartbeats 1800000 in
/-- The principal negative Lie algebra is spanned by the root spaces which
are negative for the chosen base. -/
theorem iSup_negativeRootSpaces_eq_principalWeightFiltration (b : (Φ).Base) :
    (⨆ i : {i : C.root // -(Φ).root i ∈ AddSubmonoid.closure ((Φ).root '' b.support)}, R i.val) =
      kostantWeightFiltration (k := k) (principalCartanElement b : L) 1 := by
  classical
  let cone := AddSubmonoid.closure ((Φ).root '' b.support)
  let h : L := principalCartanElement b
  let V := principalWeightSpace b
  let N := ⨆ i : {i : C.root // -(Φ).root i ∈ cone}, R i.val
  let P := ⨆ i : {i : C.root // (Φ).root i ∈ cone}, R i.val
  let B := kostantWeightFiltration (k := k) h 1
  let Ngrade := ⨆ i : {i : ℤ // i < 0}, V i.val
  let Pgrade := ⨆ i : {i : ℤ // 0 ≤ i}, V i.val
  have hNegGrade (n : ℕ) : V (-(n : ℤ)) = negativeEvenWeightSpace (k := k) h n := by
    change sl2WeightSpace (k := k) (M := L) h (2 * -(n : ℤ)) =
      sl2WeightSpace (k := k) (M := L) h ((-(2 : ℤ)) * (n : ℤ))
    rw [mul_neg, neg_mul]
  have hN : N ≤ B := by
    apply iSup_le
    intro i
    obtain ⟨n, hn, hEval⟩ := exists_negativePrincipalHeight b i.val i.prop
    have hIncl : R i.val ≤ V (-(n : ℤ)) := principalRootSpace_le_weightSpace b i.val (by
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_natCast, mul_neg] using hEval)
    rw [hNegGrade] at hIncl
    exact hIncl.trans (negativeEvenWeightSpace_le_filtration h hn)
  have hP : C.toSubmodule ⊔ P ≤ Pgrade := by
    refine sup_le ?_ (iSup_le fun i => ?_)
    · rw [← principalWeightSpace_zero_eq_cartan b]
      exact le_iSup_of_le (⟨0, le_rfl⟩ : {i : ℤ // 0 ≤ i}) le_rfl
    · obtain ⟨n, _, hn⟩ := exists_positivePrincipalHeight b i.val i.prop
      have hIncl : R i.val ≤ V (n : ℤ) := principalRootSpace_le_weightSpace b i.val (by
        simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hn)
      exact hIncl.trans (le_iSup_of_le (⟨n, Int.natCast_nonneg n⟩ : {i : ℤ // 0 ≤ i}) le_rfl)
  have hB : B ≤ Ngrade := by
    apply iSup_le
    intro i
    rw [← hNegGrade]
    exact le_iSup_of_le (⟨-(i.val : ℤ), by have := i.prop; omega⟩ : {i : ℤ // i < 0}) le_rfl
  have hV : iSupIndep V := by
    apply (LieModule.toEnd k L L h).eigenspaces_iSupIndep.comp
    intro i j hij
    have hh := Int.cast_injective hij
    omega
  letI : DirectSum.Decomposition V :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hV (iSup_principalWeightSpace_eq_top b)).chooseDecomposition
  have hDisj : Disjoint Ngrade Pgrade :=
    directSum_disjoint_iSup_of_disjoint_indices V (fun i => i < 0) (fun i => 0 ≤ i) fun _ hx => not_le_of_gt hx
  have hSpan : (C.toSubmodule ⊔ P) ⊔ N = ⊤ := by
    apply eq_top_iff.mpr
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top k C L)]
    apply iSup_le
    intro α
    by_cases hα : α = 0
    · subst α
      rw [show genWeightSpace L (0 : C → k) = C.toLieSubmodule from rootSpace_zero_eq k L C]
      exact le_sup_left.trans le_sup_left
    · by_cases hSpace : rootSpace C α = ⊥
      · change (rootSpace C α).toSubmodule ≤ _
        rw [hSpace, LieSubmodule.bot_toSubmodule]
        exact bot_le
      · let β : Weight k C L := ⟨α, hSpace⟩
        let i : C.root := ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
        change R i ≤ _
        rcases b.root_mem_or_neg_mem i with hPos | hNeg
        · have hi : R i ≤ P := le_iSup (fun i : {i : C.root // (Φ).root i ∈ cone} => R i.val) ⟨i, hPos⟩
          exact hi.trans (le_sup_right.trans le_sup_left)
        · have hi : R i ≤ N := le_iSup (fun i : {i : C.root // -(Φ).root i ∈ cone} => R i.val) ⟨i, hNeg⟩
          exact hi.trans le_sup_right
  change N = B
  refine le_antisymm hN (fun x hx => ?_)
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hSpan.symm ▸ (Submodule.mem_top : x ∈ ⊤))
  have hU : u ∈ B := (add_sub_cancel_right u v) ▸ B.sub_mem hx (hN hv)
  have hu₀ : u = 0 := Submodule.disjoint_def.mp hDisj u (hB hU) (hP hu)
  rwa [hu₀, zero_add]

end

end EValuesFactorization
