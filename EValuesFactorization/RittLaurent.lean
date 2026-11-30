import EValuesFactorization.FractionalBound
import EValuesFactorization.RittSupportLattice

/-! Compatibility of exponential lattice inclusions with Laurent power substitution. -/

namespace EValuesFactorization

noncomputable section

open scoped BigOperators

local notation "k₀" => WideE.AlgebraicComplex

local instance rittLaurentExponentialAlgebra : Algebra k₀ exponentialAlgebra :=
  exponentialAlgebra.algebra

local instance rittLaurentStageAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

/-- The Laurent model of a stage using integral coordinates on its exponent group. -/
def latticeLaurentEquiv {ι : Type*} {H : AddSubgroup k₀} (c : H ≃+ (ι →₀ ℤ)) :
    exponentialSubgroupAlgebra H ≃ₐ[k₀] LaurentLattice ι k₀ :=
  (exponentialSubgroupEquiv H exponentialIndependence).symm.trans (AddMonoidAlgebra.domCongr k₀ k₀ c)

private theorem exponentialSubgroupEquiv_refine {H J : AddSubgroup k₀} (h : H ≤ J)
    (a : exponentialSubgroupAlgebra H) :
    (exponentialSubgroupEquiv J exponentialIndependence).symm
        (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h) a) =
      Finsupp.mapDomain (AddSubgroup.inclusion h) ((exponentialSubgroupEquiv H exponentialIndependence).symm a) := by
  let e := exponentialSubgroupEquiv H exponentialIndependence
  apply (exponentialSubgroupEquiv J exponentialIndependence).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  have ha := congrArg (fun x : exponentialSubgroupAlgebra H => (x : ℂ)) (e.apply_symm_apply a)
  change exponentialEval (Finsupp.mapDomain H.subtype (e.symm a)) = (a : ℂ) at ha
  change (a : ℂ) = exponentialEval (Finsupp.mapDomain J.subtype
    (Finsupp.mapDomain (AddSubgroup.inclusion h) (e.symm a)))
  rw [← Finsupp.mapDomain_comp]
  exact ha.symm

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- The inclusion into a divided lattice becomes simultaneous power substitution. -/
theorem latticeLaurentEquiv_divided_apply {ι : Type*} {H : AddSubgroup k₀} (c : H ≃+ (ι →₀ ℤ))
    (n : ℕ) (hn : 0 < n) (a : exponentialSubgroupAlgebra H) :
    latticeLaurentEquiv ((dividedExponentsEquiv H n hn).trans c)
        (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono (le_dividedExponents H n)) a) =
      laurentPowerSubstitution n (latticeLaurentEquiv c a) := by
  let d := dividedExponentsEquiv H n hn
  let h := le_dividedExponents H n
  let t := (exponentialSubgroupEquiv H exponentialIndependence).symm a
  have he := exponentialSubgroupEquiv_refine h a
  change Finsupp.equivMapDomain (d.trans c).toEquiv
        ((exponentialSubgroupEquiv (dividedExponents H n) exponentialIndependence).symm
          (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h) a)) =
      Finsupp.mapDomain (fun v : ι →₀ ℤ => n • v) (Finsupp.equivMapDomain c.toEquiv t)
  rw [he, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  apply congrArg (fun f => Finsupp.mapDomain f t)
  funext x
  change c (d (AddSubgroup.inclusion h x)) = n • c x
  rw [dividedExponentsEquiv_inclusion, map_nsmul]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- An exponential support that generates its stage maps to a generating support
in Laurent coordinates, preserving membership of the origin. -/
theorem latticeLaurentEquiv_generates_support {ι : Type*} {H : AddSubgroup k₀}
    (c : H ≃+ (ι →₀ ℤ)) (a : exponentialSubgroupAlgebra H)
    (hgen : AddSubgroup.closure
      ((algebraicExponentialGroupAlgebraEquiv.symm (exponentialSubgroupToAlgebra H a)).support : Set k₀) = H)
    (hzero : 0 ∈ (algebraicExponentialGroupAlgebraEquiv.symm (exponentialSubgroupToAlgebra H a)).support) :
    AddSubgroup.closure ((latticeLaurentEquiv c a).support : Set (ι →₀ ℤ)) = ⊤ ∧
      0 ∈ (latticeLaurentEquiv c a).support := by
  let e := algebraicExponentialGroupAlgebraEquiv
  let j := exponentialSubgroupToAlgebra H
  let p := latticeLaurentEquiv c a
  let pH := (exponentialSubgroupEquiv H exponentialIndependence).symm a
  let m := H.subtype.comp c.symm.toAddMonoidHom
  have hminj : Function.Injective m := Subtype.val_injective.comp c.symm.injective
  have hm : Finsupp.mapDomain m p = e.symm (j a) := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    have ha := congrArg (fun x : exponentialSubgroupAlgebra H => (x : ℂ))
      ((exponentialSubgroupEquiv H exponentialIndependence).apply_symm_apply a)
    change exponentialEval (Finsupp.mapDomain H.subtype pH) = (a : ℂ) at ha
    change exponentialEval
        (Finsupp.mapDomain m (Finsupp.equivMapDomain c.toEquiv pH)) = (a : ℂ)
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have hcomp : m ∘ c.toEquiv = (H.subtype : H → k₀) := by
      funext x
      change ((c.symm (c x) : H) : k₀) = (x : k₀)
      rw [c.symm_apply_apply]
    rw [hcomp]
    exact ha
  have himage : (e.symm (j a)).support = p.support.image m := by
    rw [← hm, Finsupp.mapDomain_support_of_injective hminj]
  constructor
  · apply (AddSubgroup.map_injective hminj)
    rw [AddMonoidHom.map_closure, ← Finset.coe_image, ← himage, hgen, ← AddMonoidHom.range_eq_map]
    ext a
    constructor
    · intro ha
      refine ⟨c ⟨a, ha⟩, ?_⟩
      change ((c.symm (c ⟨a, ha⟩) : H) : k₀) = a
      rw [c.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      exact (c.symm a).property
  · change 0 ∈ (e.symm (j a)).support at hzero
    rw [himage] at hzero
    obtain ⟨b, hb, hmb⟩ := Finset.mem_image.mp hzero
    have h0 := hminj (hmb.trans (map_zero m).symm)
    exact h0 ▸ hb

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
private theorem two_le_rank_of_nonsimple_stage {H : AddSubgroup k₀} {d : ℕ}
    (b : Basis (Fin d) ℤ H) {x : exponentialSubgroupAlgebra H} (hx : Irreducible x)
    (hdir : exponentialSupportDirection (exponentialSubgroupToAlgebra H x) =
      Submodule.span ℚ (H : Set k₀))
    (hn : ∀ l, ¬ IsSimpleOnLine (exponentialSubgroupToAlgebra H x) l) :
    2 ≤ d := by
  by_contra! hd
  let j := exponentialSubgroupToAlgebra H
  have h0 : j x ≠ 0 := fun h => hx.ne_zero ((Subalgebra.inclusion_injective _) (h.trans (map_zero j).symm))
  have hu : ¬ IsUnit (j x) := fun h => hx.not_isUnit ((isUnit_exponentialSubgroupToAlgebra_iff H x).mp h)
  suffices hline : ∃ v : k₀, v ≠ 0 ∧ Submodule.span ℚ (H : Set k₀) ≤ Submodule.span ℚ {v} by
    obtain ⟨v, hv, h⟩ := hline
    exact hn _ (isSimpleOnLine_of_supportDirection_le h0 hu hv (hdir ▸ h))
  have hcases : d = 0 ∨ d = 1 := by omega
  rcases hcases with rfl | rfl
  · refine ⟨1, one_ne_zero, Submodule.span_le.mpr ?_⟩
    intro a ha
    have hz : (⟨a, ha⟩ : H) = 0 := by
      apply b.repr.injective
      exact Subsingleton.elim _ _
    have hza : a = 0 := congrArg (fun h : H => (h : k₀)) hz
    rw [hza]
    exact (Submodule.span ℚ ({1} : Set k₀)).zero_mem
  · let v := (b 0 : k₀)
    have hv : v ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
    refine ⟨v, hv, Submodule.span_le.mpr ?_⟩
    intro a ha
    let aH : H := ⟨a, ha⟩
    have h := congrArg (fun h : H => (h : k₀)) (b.sum_repr aH)
    rw [Fin.sum_univ_one] at h
    change (b.repr aH 0) • v = a at h
    rw [← h, ← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

open scoped nonZeroDivisors in
private theorem exists_associated_representatives {R : Type*} [CommRing R] [IsDomain R]
    (x : R) (hx : x ≠ 0) (s : Multiset (FactorClasses R))
    (hs : ∀ a ∈ s, ¬ IsUnit a) (hprod : s.prod = FactorClasses.of x hx) :
    ∃ t : Multiset R, (∀ a ∈ t, ¬ IsUnit a) ∧ Associated t.prod x ∧ t.card = s.card := by
  classical
  have hrep (a : {a // a ∈ s}) := (a : FactorClasses R).exists_rep
  choose f hf hfClass using hrep
  let t := s.attach.map f
  let j := (nonZeroDivisors (Associates R)).subtype
  have hmap : t.map (Associates.mkMonoidHom : R →* Associates R) = s.map j := by
    calc
      t.map (Associates.mkMonoidHom : R →* Associates R) =
          s.attach.map (fun a => Associates.mk (f a)) := by
        rw [show t = s.attach.map f from rfl, Multiset.map_map]
        rfl
      _ = s.attach.map (fun a => j a.val) := Multiset.map_congr rfl fun a _ =>
        congrArg Subtype.val (hfClass a)
      _ = s.map j := by
        change s.attach.map (j ∘ Subtype.val) = s.map j
        rw [← Multiset.map_map, s.attach_map_val]
  refine ⟨t, ?_, ?_, by simp [t]⟩
  · intro a ha hu
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    exact hs b b.property (hfClass b ▸ (FactorClasses.isUnit_of_iff (hf b)).mpr hu)
  · apply Associates.mk_eq_mk_iff_associated.mp
    have h := congrArg j hprod
    change j s.prod = Associates.mk x at h
    rw [map_multiset_prod] at h
    change (Associates.mkMonoidHom : R →* Associates R) t.prod = Associates.mk x
    rw [map_multiset_prod, hmap, h]

/-- The Laurent factor bound needed on irreducibles whose support generates
the lattice and contains the origin. -/
def LaurentExponentialFactorBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ p : LaurentLattice (Fin d) k₀,
    Irreducible p → AddSubgroup.closure (p.support : Set (Fin d →₀ ℤ)) = ⊤ →
    0 ∈ p.support →
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → ∀ s : Multiset (LaurentLattice (Fin d) k₀),
      (∀ a ∈ s, ¬ IsUnit a) → Associated s.prod (laurentPowerSubstitution n p) → s.card ≤ N

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
/-- The remaining Laurent bound implies the required ambient bound in the
exponential ring. -/
theorem exponentialStageFactorBound_of_laurentFactorBound (bound : LaurentExponentialFactorBound) :
    ExponentialStageFactorBound := by
  intro H _ a ha hn
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  have hxi := (FactorClasses.irreducible_of_iff hx).mp ha
  obtain ⟨S, _, hS, y, hy, hassoc, hdir, hzero, hgen⟩ := exists_fullSpan_stage_irreducible H hxi
  let jH := exponentialSubgroupToAlgebra H
  let jS := exponentialSubgroupToAlgebra S
  have hjx : jH x ≠ 0 := fun h => hx ((Subalgebra.inclusion_injective _) (h.trans (map_zero jH).symm))
  have hjy : jS y ≠ 0 := fun h => hy.ne_zero ((Subalgebra.inclusion_injective _) (h.trans (map_zero jS).symm))
  have hclass : exponentialStageClassMap S (FactorClasses.of y hy.ne_zero) =
      exponentialStageClassMap H (FactorClasses.of x hx) := by
    simp only [exponentialStageClassMap, FactorClasses.map_of]
    exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hassoc.symm)
  have hns (l) : ¬ IsSimpleOnLine (jS y) l := by
    intro hs
    apply hn l
    rw [show exponentialStageClassMap H (FactorClasses.of x hx) = FactorClasses.of (jH x) hjx
      from FactorClasses.map_of _ _ x hx, simpleClassOnLine_of_iff]
    exact hs.of_associated hassoc.symm
  letI : NoZeroSMulDivisors ℤ k₀ := NoZeroSMulDivisors.int_of_charZero k₀ k₀
  obtain ⟨d, ⟨b⟩⟩ := addSubgroup_exists_fin_basis S hS
  have hd := two_le_rank_of_nonsimple_stage b hy hdir hns
  let c := b.repr.toAddEquiv
  let e := latticeLaurentEquiv c
  obtain ⟨hgens, h₀⟩ := latticeLaurentEquiv_generates_support c y hgen hzero
  have hp : Irreducible (e y) := hy.map e.toMulEquiv
  obtain ⟨N, hN⟩ := bound d hd (e y) hp hgens h₀
  refine ⟨N, fun s hs hprod => ?_⟩
  rw [← hclass] at hprod
  obtain ⟨n, hnp, t, ht, htp, hcard⟩ :=
    exists_dividedExponents_factorization S _ s hprod hs
  let J := dividedExponents S n
  let j := latticeLaurentEquiv ((dividedExponentsEquiv S n hnp).trans c)
  letI := laurentLattice_isDomain (ι := Fin d) (R := k₀)
  let m := FactorClasses.map j.toRingEquiv.toRingHom j.injective
  let z := Subalgebra.inclusion (exponentialSubgroupAlgebra_mono (le_dividedExponents S n)) y
  have hz : j z = laurentPowerSubstitution n (e y) := latticeLaurentEquiv_divided_apply c n hnp y
  have hzne : j z ≠ 0 := by
    rw [hz]
    exact fun h => hp.ne_zero (laurentPowerSubstitution_injective hnp.ne' (h.trans (map_zero _).symm))
  have hprod' : (t.map m).prod = FactorClasses.of (j z) hzne := by
    rw [← map_multiset_prod, htp]
    simp only [m, exponentialStageClassRefine, FactorClasses.map_of]
    rfl
  have hunit' (u : FactorClasses (LaurentLattice (Fin d) k₀)) (hu : u ∈ t.map m) : ¬ IsUnit u := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hu
    obtain ⟨w, hw, rfl⟩ := v.exists_rep
    intro h
    change IsUnit (FactorClasses.map _ _ (FactorClasses.of w hw)) at h
    rw [FactorClasses.map_of, FactorClasses.isUnit_of_iff] at h
    have h' : IsUnit w := by
      have hmapped := h.map j.symm
      change IsUnit (j.symm (j w)) at hmapped
      simpa only [j.symm_apply_apply] using hmapped
    exact ht _ hv ((FactorClasses.isUnit_of_iff hw).mpr h')
  obtain ⟨u, hu, hp', hcu⟩ := exists_associated_representatives _ hzne _ hunit' hprod'
  rw [hz] at hp'
  have hlen := hN n hnp u hu hp'
  simpa only [hcu, Multiset.card_map, hcard] using hlen

/-- The uniform bound on the Laurent models needed for Ritt factorization. -/
theorem laurentExponentialFactorBound : LaurentExponentialFactorBound := by
  classical
  intro d hd p hp hgen hzero
  letI : IsAlgClosed k₀ := IsAlgClosure.isAlgClosed ℚ
  letI : UniqueFactorizationMonoid (LaurentLattice (Fin d) k₀) :=
    uniqueFactorizationMonoid_of_isLocalization (laurentMonomialDenominators (Fin d) k₀)
  refine ⟨d.factorial * ∏ i : Fin d, (laurentWidth i p).toNat, ?_⟩
  intro n hn s hs hprod
  have hd' : 2 ≤ Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd
  simpa only [Fintype.card_fin] using
    laurentPowerSubstitution_factorCount_le hd' hp hzero hgen hn.ne' s hs hprod

/-- Ritt's mixed factorization for the actual exponential coefficient ring. -/
theorem ritt_existsUnique (x : FactorClasses exponentialAlgebra) :
    ∃! s : MixedFactors (FactorClasses exponentialAlgebra) (Submodule ℚ k₀),
      IsMixedFactorization SimpleClassOnLine x s :=
  ritt_existsUnique_of_stageFactorBound
    (exponentialStageFactorBound_of_laurentFactorBound laurentExponentialFactorBound) x

end

end EValuesFactorization
