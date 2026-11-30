import EValuesFactorization.RittRefinement

/-! Normalizing a finite-stage irreducible restricts it to the lattice generated
by its translated support, which spans exactly its rational support direction. -/

namespace EValuesFactorization

noncomputable section

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance rittSupportExponentialAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

local instance rittSupportStageAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

private theorem supportDirection_eq_span_of_origin (p : AddMonoidAlgebra k₀ k₀)
    (h : 0 ∈ p.support) : supportDirection p = Submodule.span ℚ (p.support : Set k₀) := by
  apply le_antisymm
  · exact (supportDirection_le_iff _ _).mpr fun a ha b hb =>
      Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  · apply Submodule.span_le.mpr
    intro a ha
    simpa only [sub_zero] using (supportDirection_le_iff p _).mp le_rfl a ha 0 h

private theorem associated_of_subgroup_image (H : AddSubgroup k₀)
    {a b : exponentialSubgroupAlgebra H}
    (h : Associated (exponentialSubgroupToAlgebra H a) (exponentialSubgroupToAlgebra H b)) :
    Associated a b :=
  associated_of_dvd_dvd ((exponentialSubgroup_dvd_iff H a b).mp h.dvd)
    ((exponentialSubgroup_dvd_iff H b a).mp h.dvd')

theorem isUnit_exponentialSubgroupToAlgebra_iff (H : AddSubgroup k₀) (x : exponentialSubgroupAlgebra H) :
    IsUnit (exponentialSubgroupToAlgebra H x) ↔ IsUnit x := by
  have h1 : exponentialSubgroupToAlgebra H 1 = 1 := (exponentialSubgroupToAlgebra H).map_one
  rw [isUnit_iff_dvd_one, isUnit_iff_dvd_one, ← h1]
  exact exponentialSubgroup_dvd_iff H x 1

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- A lattice irreducible has an associated irreducible on a smaller lattice
whose rational span is exactly its support direction. -/
theorem exists_fullSpan_stage_irreducible (H : AddSubgroup k₀)
    {a : exponentialSubgroupAlgebra H} (ha : Irreducible a) :
    ∃ (S : AddSubgroup k₀) (_ : S ≤ H) (_ : S.FG) (b : exponentialSubgroupAlgebra S),
      Irreducible b ∧
        Associated (exponentialSubgroupToAlgebra H a) (exponentialSubgroupToAlgebra S b) ∧
        exponentialSupportDirection (exponentialSubgroupToAlgebra S b) = Submodule.span ℚ (S : Set k₀) ∧
        let p := algebraicExponentialGroupAlgebraEquiv.symm (exponentialSubgroupToAlgebra S b)
        0 ∈ p.support ∧ AddSubgroup.closure (p.support : Set k₀) = S := by
  classical
  let e := algebraicExponentialGroupAlgebraEquiv
  let j := exponentialSubgroupToAlgebra H
  let p := e.symm (j a)
  have hl (x : exponentialSubgroupAlgebra H) : j x = 0 ↔ x = 0 :=
    ⟨fun h => (Subalgebra.inclusion_injective _) (h.trans (map_zero j).symm), fun h => h ▸ map_zero j⟩
  have hp : p ≠ 0 := e.symm.toRingEquiv.map_ne_zero_iff.mpr (fun h => ha.ne_zero ((hl a).mp h))
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hp
  let m : AddMonoidAlgebra k₀ k₀ := AddMonoidAlgebra.single (-t) 1
  let q := m * p
  let S := AddSubgroup.closure (q.support : Set k₀)
  have hS : S ≤ H := by
    apply (AddSubgroup.closure_le H).mpr
    have h (z : k₀) (hz : z ∈ p.support) : z ∈ H :=
      (mem_exponentialSubgroupAlgebra_iff_support H (j a)).mp a.property z hz
    intro u hu
    change u ∈ (AddMonoidAlgebra.single (-t) (1 : k₀) * p).support at hu
    rw [AddMonoidAlgebra.support_single_mul p _ (fun _ => by simp only [one_mul])] at hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    exact H.add_mem (H.neg_mem (h t ht)) (h v hv)
  have h0 : 0 ∈ q.support := by
    change (0 : k₀) ∈ (AddMonoidAlgebra.single (-t) (1 : k₀) * p).support
    rw [AddMonoidAlgebra.support_single_mul p _ (fun _ => by simp only [one_mul])]
    exact Finset.mem_map.mpr ⟨t, ht, neg_add_cancel t⟩
  have hspan : Submodule.span ℚ (S : Set k₀) = Submodule.span ℚ (q.support : Set k₀) := by
    change Submodule.span ℚ (AddSubgroup.closure (q.support : Set k₀) : Set k₀) = _
    rw [← Submodule.span_int_eq_addSubgroup_closure]
    exact Submodule.span_span_of_tower ℤ ℚ _
  have hq : (e q : ℂ) ∈ exponentialSubgroupAlgebra S := by
    apply (mem_exponentialSubgroupAlgebra_iff_support S (e q)).mpr
    intro v hv
    change v ∈ (e.symm (e q)).support at hv
    rw [e.symm_apply_apply] at hv
    exact AddSubgroup.subset_closure hv
  let b : exponentialSubgroupAlgebra S := ⟨e q, hq⟩
  let f := Subalgebra.inclusion (exponentialSubgroupAlgebra_mono hS)
  have hm : IsUnit (e m) := by
    apply isUnit_of_mul_eq_one (e m) (e (AddMonoidAlgebra.single t 1))
    simp only [← map_mul, m, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]
  have hassoc : Associated (j a) (exponentialSubgroupToAlgebra S b) := by
    obtain ⟨u, hu⟩ := hm
    refine ⟨u, ?_⟩
    change j a * (u : B₀) = e q
    rw [hu, show q = m * p from rfl, map_mul, show e p = j a from e.apply_symm_apply _, mul_comm]
  have hH : Irreducible (f b) := (associated_of_subgroup_image H (show Associated (j a) (j (f b)) from hassoc)).irreducible ha
  have hunit (z : exponentialSubgroupAlgebra S) (hz : IsUnit (f z)) : IsUnit z :=
    (isUnit_exponentialSubgroupToAlgebra_iff S z).mp (show IsUnit (j (f z)) from hz.map j)
  have hb : Irreducible b := by
    refine ⟨fun hu => hH.not_isUnit (hu.map f), fun x y h => ?_⟩
    have hxy : f b = f x * f y := (congrArg f h).trans (map_mul f x y)
    exact (hH.isUnit_or_isUnit hxy).imp (hunit x) (hunit y)
  refine ⟨S, hS, ⟨q.support, rfl⟩, b, hb, hassoc, ?_, ?_⟩
  · change supportDirection (e.symm (e q)) = _
    rw [e.symm_apply_apply, supportDirection_eq_span_of_origin q h0, hspan]
  · change 0 ∈ (e.symm (e q)).support ∧ AddSubgroup.closure ((e.symm (e q)).support : Set k₀) = S
    rw [e.symm_apply_apply]
    exact ⟨h0, rfl⟩

end

end EValuesFactorization
