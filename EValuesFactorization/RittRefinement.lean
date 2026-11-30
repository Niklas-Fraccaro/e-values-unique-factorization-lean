import EValuesFactorization.RittExistence

/-! Exponent denominators and passage from finite lattice bounds to ambient
factorizations in the exponential algebra. -/

namespace EValuesFactorization

noncomputable section

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra
local notation "C₀" => FactorClasses B₀

local instance rittRefinementExponentialAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra

local instance rittRefinementStageAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

/-- Exponents that enter the original subgroup after multiplication by the denominator. -/
def dividedExponents (H : AddSubgroup k₀) (n : ℕ) : AddSubgroup k₀ :=
  H.comap
    { toFun := fun x => n • x
      map_zero' := nsmul_zero n
      map_add' := fun x y => nsmul_add x y n }

theorem le_dividedExponents (H : AddSubgroup k₀) (n : ℕ) : H ≤ dividedExponents H n :=
  fun _ hx => H.nsmul_mem hx n

/-- Multiplication by the denominator identifies the divided and original exponent groups. -/
def dividedExponentsEquiv (H : AddSubgroup k₀) (n : ℕ) (hn : 0 < n) :
    dividedExponents H n ≃+ H := by
  let f : dividedExponents H n →+ H :=
    { toFun := fun x => ⟨n • (x : k₀), x.property⟩
      map_zero' := Subtype.ext (nsmul_zero n)
      map_add' := fun x y => Subtype.ext (nsmul_add (x : k₀) (y : k₀) n) }
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have h' : (n : ℚ) • (x : k₀) = (n : ℚ) • (y : k₀) := by
      simpa only [Nat.cast_smul_eq_nsmul] using congrArg (fun a : H => (a : k₀)) h
    simpa only [smul_smul, inv_mul_cancel₀ hnq, one_smul] using
      congrArg (fun x : k₀ => (n : ℚ)⁻¹ • x) h'
  · intro x
    have h : n • ((n : ℚ)⁻¹ • (x : k₀)) = (x : k₀) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hnq, one_smul]
    refine ⟨⟨(n : ℚ)⁻¹ • (x : k₀), ?_⟩, Subtype.ext h⟩
    change n • ((n : ℚ)⁻¹ • (x : k₀)) ∈ H
    exact h.symm ▸ x.property

theorem dividedExponentsEquiv_inclusion (H : AddSubgroup k₀) (n : ℕ) (hn : 0 < n) (x : H) :
    dividedExponentsEquiv H n hn (AddSubgroup.inclusion (le_dividedExponents H n) x) = n • x :=
  Subtype.ext rfl

/-- An exponent in the rational span of an integral lattice has a denominator in that lattice. -/
theorem exists_pos_nsmul_mem_of_mem_span (H : AddSubgroup k₀) {x : k₀}
    (hx : x ∈ Submodule.span ℚ (H : Set k₀)) : ∃ n : ℕ, 0 < n ∧ n • x ∈ H := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, Nat.one_pos, by simpa only [one_nsmul] using hx⟩
  | zero => exact ⟨1, Nat.one_pos, by simpa only [one_nsmul] using H.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨m, hm, hmy⟩ := hy
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    rw [nsmul_add]
    apply H.add_mem
    · rw [mul_nsmul]
      exact H.nsmul_mem hnx m
    · rw [mul_comm, mul_nsmul]
      exact H.nsmul_mem hmy n
  | smul q x _ hx =>
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨q.den * n, Nat.mul_pos q.den_pos hn, ?_⟩
    have hq : (q.den : ℚ) * q = q.num := calc
      _ = (q.den : ℚ) * ((q.num : ℚ) / q.den) :=
        congrArg ((q.den : ℚ) * ·) q.num_div_den.symm
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
    have hscalar : (((q.den * n : ℕ) : ℚ) * q) = q.num * (n : ℚ) := by
      rw [Nat.cast_mul, mul_right_comm, hq]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hscalar, ← smul_smul,
      Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem hnx q.num

/-- Finitely many exponents in a rational span belong to one divided lattice. -/
theorem exists_dividedExponents_of_finset (H : AddSubgroup k₀) (s : Finset k₀)
    (hs : ∀ a ∈ s, a ∈ Submodule.span ℚ (H : Set k₀)) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, a ∈ dividedExponents H n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | insert x s _ ih =>
    obtain ⟨n, hn, hnx⟩ := exists_pos_nsmul_mem_of_mem_span H (hs x (Finset.mem_insert_self _ _))
    obtain ⟨m, hm, hms⟩ := ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))
    refine ⟨n * m, Nat.mul_pos hn hm, fun a ha => ?_⟩
    change (n * m) • a ∈ H
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [mul_nsmul]
      exact H.nsmul_mem hnx m
    · rw [mul_comm, mul_nsmul]
      exact H.nsmul_mem (hms a ha) n

/-- Lattice membership can be read from the support of the uniquely determined exponential sum. -/
theorem mem_exponentialSubgroupAlgebra_iff_support (H : AddSubgroup k₀) (z : B₀) :
    (z : ℂ) ∈ exponentialSubgroupAlgebra H ↔
      ∀ a ∈ (algebraicExponentialGroupAlgebraEquiv.symm z).support, a ∈ H := by
  let e := algebraicExponentialGroupAlgebraEquiv
  constructor
  · rintro ⟨q, hq⟩
    have he : e.symm z = Finsupp.mapDomain H.subtype q := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext hq.symm
    intro a ha
    change a ∈ (e.symm z).support at ha
    rw [he] at ha
    exact (mem_addSubgroupAlgebra_iff H _).mp ⟨q, rfl⟩ ha
  · intro h
    obtain ⟨q, hq⟩ := (mem_addSubgroupAlgebra_iff H (e.symm z)).mpr fun a ha => h a ha
    refine ⟨q, ?_⟩
    change exponentialEval (Finsupp.mapDomain H.subtype q) = (z : ℂ)
    change Finsupp.mapDomain H.subtype q = e.symm z at hq
    rw [hq]
    exact congrArg (fun x : B₀ => (x : ℂ)) (e.apply_symm_apply z)

private theorem supportDirection_of_stage_le (H : AddSubgroup k₀) (x : exponentialSubgroupAlgebra H) :
    exponentialSupportDirection (exponentialSubgroupToAlgebra H x) ≤ Submodule.span ℚ (H : Set k₀) := by
  let z := exponentialSubgroupToAlgebra H x
  have hz : ∀ a ∈ (algebraicExponentialGroupAlgebraEquiv.symm z).support, a ∈ H :=
    (mem_exponentialSubgroupAlgebra_iff_support H z).mp x.property
  exact (supportDirection_le_iff _ _).mpr fun a ha b hb =>
    Submodule.sub_mem _ (Submodule.subset_span (hz a ha)) (Submodule.subset_span (hz b hb))

/-- Up to a unit, each nonzero factor of an element supported in a lattice can
be represented using exponents in the rational span of that lattice. -/
theorem exists_rep_in_span_of_dvd_stage (H : AddSubgroup k₀) (a : exponentialSubgroupAlgebra H)
    (ha : a ≠ 0) (b : C₀) (hd : b ∣ exponentialStageClassMap H (FactorClasses.of a ha)) :
    ∃ (y : B₀) (hy : y ≠ 0), FactorClasses.of y hy = b ∧
      ∀ t ∈ (algebraicExponentialGroupAlgebraEquiv.symm y).support,
        t ∈ Submodule.span ℚ (H : Set k₀) := by
  let j := exponentialSubgroupToAlgebra H
  have hja : j a ≠ 0 := fun h => ha ((Subalgebra.inclusion_injective _)
    (h.trans (map_zero j).symm))
  obtain ⟨v, hv, rfl⟩ := b.exists_rep
  have hmap : exponentialStageClassMap H (FactorClasses.of a ha) = FactorClasses.of (j a) hja :=
    FactorClasses.map_of j.toRingHom _ a ha
  rw [hmap] at hd
  obtain ⟨w, hw⟩ := (FactorClasses.of_dvd_of hv hja).mp hd
  have hw0 : w ≠ 0 := right_ne_zero_of_mul (hw ▸ hja)
  have hspan : exponentialSupportDirection v ≤ Submodule.span ℚ (H : Set k₀) :=
    le_sup_left.trans (by
      rw [← exponentialSupportDirection_mul hv hw0, ← hw]
      exact supportDirection_of_stage_le H a)
  let e := algebraicExponentialGroupAlgebraEquiv
  let p := e.symm v
  have hp : p ≠ 0 := e.symm.toRingEquiv.map_ne_zero_iff.mpr hv
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hp
  let z : AddMonoidAlgebra k₀ k₀ := AddMonoidAlgebra.single (-t) 1
  have hu : IsUnit (e z) := by
    let z' : AddMonoidAlgebra k₀ k₀ := AddMonoidAlgebra.single t 1
    apply isUnit_of_mul_eq_one (e z) (e z')
    simp only [← map_mul, z, z', AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]
  let y := e (z * p)
  have hyprod : y = v * e z := by rw [show y = e (z * p) from rfl, mul_comm z p, map_mul, e.apply_symm_apply]
  have hy : y ≠ 0 := by
    rw [hyprod]
    exact mul_ne_zero hv hu.ne_zero
  refine ⟨y, hy, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hu
    have h : Associated v y := ⟨u, by rw [hu, ← hyprod]⟩
    exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr h.symm)
  · intro b hb
    have h : b ∈ (z * p).support := by
      change b ∈ (e.symm (e (z * p))).support at hb
      simpa only [e.symm_apply_apply] using hb
    rw [show z = AddMonoidAlgebra.single (-t) 1 from rfl,
      AddMonoidAlgebra.support_single_mul p (1 : k₀) (fun _ => by simp only [one_mul])] at h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h
    change -t + u ∈ Submodule.span ℚ (H : Set k₀)
    rw [add_comm, ← sub_eq_add_neg]
    exact (supportDirection_le_iff p _).mp hspan u hu t ht

/-- Equality of nonzero associate classes descends to the exponent lattice. -/
theorem exponentialStageClassMap_injective (H : AddSubgroup k₀) :
    Function.Injective (exponentialStageClassMap H) := by
  let j := exponentialSubgroupToAlgebra H
  intro x y h
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  obtain ⟨b, hb, rfl⟩ := y.exists_rep
  change FactorClasses.map j.toRingHom _ (FactorClasses.of a ha) =
    FactorClasses.map j.toRingHom _ (FactorClasses.of b hb) at h
  rw [FactorClasses.map_of, FactorClasses.map_of] at h
  have hab : Associated (j a) (j b) :=
    Associates.mk_eq_mk_iff_associated.mp (congrArg Subtype.val h)
  exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr (associated_of_dvd_dvd
    ((exponentialSubgroup_dvd_iff H a b).mp hab.dvd)
    ((exponentialSubgroup_dvd_iff H b a).mp hab.dvd')))

/-- Enlarge the lattice on nonzero associate classes. -/
def exponentialStageClassRefine {H J : AddSubgroup k₀} (h : H ≤ J) :
    FactorClasses (exponentialSubgroupAlgebra H) →* FactorClasses (exponentialSubgroupAlgebra J) :=
  FactorClasses.map (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h)).toRingHom
    (Subalgebra.inclusion_injective _)

theorem exponentialStageClassMap_refine {H J : AddSubgroup k₀} (h : H ≤ J)
    (a : FactorClasses (exponentialSubgroupAlgebra H)) :
    exponentialStageClassMap J (exponentialStageClassRefine h a) = exponentialStageClassMap H a := by
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  simp only [exponentialStageClassMap, exponentialStageClassRefine, FactorClasses.map_of]
  rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
/-- Any finite factorization of a lattice class in the ambient ring comes from a
single divided lattice, with its number of nonunit factors preserved. -/
theorem exists_dividedExponents_factorization (H : AddSubgroup k₀)
    (a : FactorClasses (exponentialSubgroupAlgebra H))
    (s : Multiset C₀) (hp : s.prod = exponentialStageClassMap H a)
    (hunit : ∀ b ∈ s, ¬ IsUnit b) :
    ∃ (n : ℕ) (_ : 0 < n) (t : Multiset (FactorClasses (exponentialSubgroupAlgebra (dividedExponents H n)))),
      (∀ c ∈ t, ¬ IsUnit c) ∧ t.prod = exponentialStageClassRefine (le_dividedExponents H n) a ∧
        t.card = s.card := by
  classical
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  have hrep (b : {b // b ∈ s}) :=
    exists_rep_in_span_of_dvd_stage H x hx b (hp ▸ Multiset.dvd_prod b.property)
  choose y hy hyClass hySupport using hrep
  let p (b : {b // b ∈ s}) := algebraicExponentialGroupAlgebraEquiv.symm (y b)
  let E := s.attach.toFinset.biUnion fun b => (p b).support
  have hspan (e : k₀) (he : e ∈ E) : e ∈ Submodule.span ℚ (H : Set k₀) := by
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp he
    exact hySupport b e hb
  obtain ⟨n, hn, hE⟩ := exists_dividedExponents_of_finset H E hspan
  let J := dividedExponents H n
  have hmem (b : {b // b ∈ s}) : (y b : ℂ) ∈ exponentialSubgroupAlgebra J :=
    (mem_exponentialSubgroupAlgebra_iff_support J (y b)).mpr fun e he =>
      hE e (Finset.mem_biUnion.mpr ⟨b, by simp, he⟩)
  let yJ (b : {b // b ∈ s}) : exponentialSubgroupAlgebra J := ⟨y b, hmem b⟩
  have hyJ (b : {b // b ∈ s}) : yJ b ≠ 0 := fun h =>
    hy b (Subtype.ext (congrArg (fun z : exponentialSubgroupAlgebra J => (z : ℂ)) h))
  let f (b : {b // b ∈ s}) := FactorClasses.of (yJ b) (hyJ b)
  have hf (b : {b // b ∈ s}) : exponentialStageClassMap J (f b) = b.val := by
    simp only [f, exponentialStageClassMap, FactorClasses.map_of]
    exact hyClass b
  let t := s.attach.map f
  have hmap : t.map (exponentialStageClassMap J) = s := by
    calc
      t.map (exponentialStageClassMap J) =
          s.attach.map ((exponentialStageClassMap J) ∘ f) := by
        rw [show t = s.attach.map f from rfl, Multiset.map_map]
      _ = s.attach.map Subtype.val := Multiset.map_congr rfl (fun b _ => hf b)
      _ = s := s.attach_map_val
  refine ⟨n, hn, t, ?_, ?_, by simp [t]⟩
  · intro c hc hu
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hc
    exact hunit b b.property (hf b ▸ hu.map (exponentialStageClassMap J))
  · apply exponentialStageClassMap_injective J
    rw [map_multiset_prod, hmap, hp, exponentialStageClassMap_refine]

/-- The bounded-length input restricted to positive integer refinements (H/n). -/
def ExponentialDividedLatticeBound : Prop :=
  ∀ (H : AddSubgroup k₀), H.FG → ∀ (a : FactorClasses (exponentialSubgroupAlgebra H)),
    Irreducible a → (∀ l, ¬ SimpleClassOnLine l (exponentialStageClassMap H a)) →
    ∃ N : ℕ, ∀ (n : ℕ), 0 < n →
      ∀ s : Multiset (FactorClasses (exponentialSubgroupAlgebra (dividedExponents H n))),
        (∀ b ∈ s, ¬ IsUnit b) → s.prod = exponentialStageClassRefine (le_dividedExponents H n) a →
        s.card ≤ N

/-- A uniform bound on the divided lattices yields the bound in the full ring. -/
theorem exponentialStageFactorBound_of_dividedLatticeBound (h : ExponentialDividedLatticeBound) :
    ExponentialStageFactorBound := by
  intro H hH a ha hn
  obtain ⟨N, hN⟩ := h H hH a ha hn
  refine ⟨N, fun s hs hp => ?_⟩
  obtain ⟨n, hn, t, ht, htp, hcard⟩ := exists_dividedExponents_factorization H a s hp hs
  rw [← hcard]
  exact hN n hn t ht htp

/-- Ritt factorization follows from a bound involving only positive integer refinements. -/
theorem ritt_existsUnique_of_dividedLatticeBound (h : ExponentialDividedLatticeBound) (x : C₀) :
    ∃! s, IsMixedFactorization SimpleClassOnLine x s :=
  ritt_existsUnique_of_stageFactorBound (exponentialStageFactorBound_of_dividedLatticeBound h) x

end

end EValuesFactorization
