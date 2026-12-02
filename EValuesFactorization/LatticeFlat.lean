import EValuesFactorization.ExponentialIndependence
import EValuesFactorization.ScalarPrime
import EValuesFactorization.ScalarStages
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! A larger exponential lattice algebra is free over a smaller one, with a
basis of monomials indexed by exponent cosets. -/

namespace EValuesFactorization

noncomputable section

open scoped QuotientAddGroup

private def cosetExponentEquiv {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    (G ⧸ H) × H ≃ G where
  toFun p := p.1.out + p.2
  invFun g := (QuotientAddGroup.mk g,
    ⟨-(QuotientAddGroup.mk (s := H) g).out + g,
      QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' _ )⟩)
  left_inv := by
    rintro ⟨q, h⟩
    have hq : QuotientAddGroup.mk (s := H) (q.out + h) = q :=
      (QuotientAddGroup.mk_add_of_mem _ h.property).trans (QuotientAddGroup.out_eq' q)
    apply Prod.ext hq
    apply Subtype.ext
    change -(QuotientAddGroup.mk (s := H) (q.out + h)).out + (q.out + h) = (h : G)
    rw [hq, neg_add_cancel_left]
  right_inv := by
    intro g
    dsimp
    rw [add_neg_cancel_left]

private def uncurryAddEquiv {ι α k : Type*} [AddCommMonoid k] :
    (ι →₀ α →₀ k) ≃+ (ι × α →₀ k) where
  toEquiv := Finsupp.finsuppProdEquiv.symm
  map_add' f g := by
    ext ⟨i, a⟩
    change (f + g).uncurry (i, a) = f.uncurry (i, a) + g.uncurry (i, a)
    simp only [Finsupp.uncurry_apply_pair, Finsupp.add_apply]

private def basisOfCosetMonomials
    {k G B E : Type*} [CommSemiring k] [AddCommGroup G]
    [CommSemiring B] [CommSemiring E] [Algebra B E]
    (H : AddSubgroup G)
    (eB : AddMonoidAlgebra k H ≃+* B) (eE : AddMonoidAlgebra k G ≃+* E)
    (hmap : ∀ p, algebraMap B E (eB p) =
      eE (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p)) :
    Basis (G ⧸ H) B E := by
  classical
  let v (q : G ⧸ H) : E := eE (AddMonoidAlgebra.single q.out 1)
  let f := Finsupp.linearCombination B v
  let e : ((G ⧸ H) →₀ B) ≃+ E :=
    (Finsupp.mapRange.addEquiv eB.symm.toAddEquiv).trans
      (uncurryAddEquiv.trans ((Finsupp.domLCongr (R := k)
        (M := k) (cosetExponentEquiv H)).toAddEquiv.trans eE.toAddEquiv))
  have hf : f.toAddMonoidHom = e.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single q b =>
      change f (Finsupp.single q b) = e (Finsupp.single q b)
      obtain ⟨p, rfl⟩ := eB.surjective b
      have hp : (Finsupp.mapRange.addEquiv eB.symm.toAddEquiv)
          (Finsupp.single q (eB p)) = Finsupp.single q p := by simp
      rw [Finsupp.linearCombination_single, Algebra.smul_def, hmap]
      change eE _ * eE _ = _
      rw [← map_mul]
      change eE _ = eE (Finsupp.domLCongr (R := k) (M := k) (cosetExponentEquiv H)
        (uncurryAddEquiv ((Finsupp.mapRange.addEquiv eB.symm.toAddEquiv)
          (Finsupp.single q (eB p)))))
      rw [hp]
      clear hp
      apply eE.injective.eq_iff.mpr
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ => simp only [map_add, add_mul, Finsupp.single_add, h₁, h₂]
      | single h c =>
        have hc : uncurryAddEquiv (Finsupp.single q (Finsupp.single h c)) =
            Finsupp.single (q, h) c := by
          ext ⟨r, a⟩
          change (Finsupp.single q (Finsupp.single h c)).uncurry (r, a) =
            Finsupp.single (q, h) c (r, a)
          rw [Finsupp.uncurry_apply_pair]
          by_cases hr : q = r <;> by_cases ha : h = a <;>
            simp [Finsupp.single_apply, Prod.mk.injEq, hr, ha]
        rw [hc, Finsupp.domLCongr_single]
        change AddMonoidAlgebra.mapDomain H.subtype (AddMonoidAlgebra.single h c) *
          AddMonoidAlgebra.single q.out 1 = _
        rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
        exact congrArg (fun g => AddMonoidAlgebra.single g c) (add_comm (h : G) q.out)
  have hb : Function.Bijective f :=
    show Function.Bijective f.toAddMonoidHom from hf.symm ▸ e.bijective
  exact Basis.ofRepr (LinearEquiv.ofBijective f hb).symm

private theorem basisOfCosetMonomials_apply
    {k G B E : Type*} [CommSemiring k] [AddCommGroup G]
    [CommSemiring B] [CommSemiring E] [Algebra B E]
    (H : AddSubgroup G)
    (eB : AddMonoidAlgebra k H ≃+* B) (eE : AddMonoidAlgebra k G ≃+* E)
    (hmap : ∀ p, algebraMap B E (eB p) =
      eE (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p)) (q : G ⧸ H) :
    basisOfCosetMonomials H eB eE hmap q = eE (AddMonoidAlgebra.single q.out 1) := by
  change Finsupp.linearCombination B _ (Finsupp.single q 1) = _
  simp

private theorem free_of_coset_monomials
    {k G B E : Type*} [CommSemiring k] [AddCommGroup G]
    [CommSemiring B] [CommSemiring E] [Algebra B E]
    (H : AddSubgroup G)
    (eB : AddMonoidAlgebra k H ≃+* B) (eE : AddMonoidAlgebra k G ≃+* E)
    (hmap : ∀ p, algebraMap B E (eB p) =
      eE (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p)) : Module.Free B E :=
  Module.Free.of_basis (basisOfCosetMonomials H eB eE hmap)

/-- Representatives of the exponent cosets give a basis for a group algebra
over the group algebra of the subgroup. -/
def addMonoidAlgebraCosetBasis {k G : Type*} [CommSemiring k] [AddCommGroup G]
    (H : AddSubgroup G) :
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
    Basis (G ⧸ H) (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) := by
  letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
  exact basisOfCosetMonomials H (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl)

theorem addMonoidAlgebraCosetBasis_apply {k G : Type*} [CommSemiring k] [AddCommGroup G]
    (H : AddSubgroup G) (q : G ⧸ H) :
    letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
    addMonoidAlgebraCosetBasis (k := k) H q = AddMonoidAlgebra.single q.out 1 := by
  letI : Algebra (AddMonoidAlgebra k H) (AddMonoidAlgebra k G) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).toRingHom.toAlgebra
  apply basisOfCosetMonomials_apply

local notation "k" => WideE.AlgebraicComplex

local instance (H : AddSubgroup k) : Algebra k (exponentialSubgroupAlgebra H) :=
  (exponentialSubgroupAlgebra H).algebra

/-- The algebra structure for an inclusion of exponential lattice stages. -/
def exponentialSubgroupExtension {H J : AddSubgroup k} (h : H ≤ J) :
    Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
  (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h)).toRingHom.toAlgebra

/-- Coset monomials make the exponential lattice transition a free module. -/
theorem exponentialSubgroupExtension_free {H J : AddSubgroup k} (h : H ≤ J) :
    @Module.Free (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) _ _
      (exponentialSubgroupExtension h).toModule := by
  letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    exponentialSubgroupExtension h
  let D := H.addSubgroupOf J
  let e := AddMonoidAlgebra.domCongr k k (AddSubgroup.addSubgroupOfEquivOfLe h)
  apply free_of_coset_monomials D
    (e.trans (exponentialSubgroupEquiv H exponentialIndependence)).toRingEquiv
    (exponentialSubgroupEquiv J exponentialIndependence).toRingEquiv
  intro p
  apply Subtype.ext
  change exponentialEval (Finsupp.mapDomain H.subtype (e p)) =
    exponentialEval (Finsupp.mapDomain J.subtype (Finsupp.mapDomain D.subtype p))
  change exponentialEval (Finsupp.mapDomain H.subtype
      (Finsupp.equivMapDomain (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv p)) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Exponential lattice transitions are faithfully flat. -/
theorem exponentialSubgroupExtension_faithfullyFlat {H J : AddSubgroup k} (h : H ≤ J) :
    @Module.FaithfullyFlat (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) _ _
      (exponentialSubgroupExtension h).toModule := by
  letI : Module (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    (exponentialSubgroupExtension h).toModule
  letI : Module.Free (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    exponentialSubgroupExtension_free h
  infer_instance

/-- Passing to a larger finite exponent lattice preserves a finite gcd up to associates. -/
theorem exponentialSubgroup_gcd_map_associated {H J : AddSubgroup k} (h : H ≤ J)
    (hH : H.FG) (hJ : J.FG)
    [NormalizedGCDMonoid (exponentialSubgroupAlgebra H)]
    [NormalizedGCDMonoid (exponentialSubgroupAlgebra J)]
    {ι : Type*} (s : Finset ι) (a : ι → exponentialSubgroupAlgebra H) :
    Associated (s.gcd fun i => Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h) (a i))
      (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono h) (s.gcd a)) := by
  letI : Algebra (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    exponentialSubgroupExtension h
  letI : Module (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    (exponentialSubgroupExtension h).toModule
  letI : Module.Free (exponentialSubgroupAlgebra H) (exponentialSubgroupAlgebra J) :=
    exponentialSubgroupExtension_free h
  letI := exponentialSubgroup_factorial exponentialIndependence H hH
  letI := exponentialSubgroup_factorial exponentialIndependence J hJ
  exact gcd_map_associated_of_goingDown s a (Subalgebra.inclusion_injective _)

/-- The inclusion of a stage into the full exponential coefficient algebra. -/
abbrev exponentialSubgroupToAlgebra (H : AddSubgroup k) :=
  Subalgebra.inclusion (exponentialSubgroupAlgebra_le H)

local instance latticeFlatExponentialAlgebra : Algebra k exponentialAlgebra :=
  exponentialAlgebra.algebra

/-- The full exponential algebra as an algebra over an exponent subgroup. -/
def exponentialSubgroupFullExtension (H : AddSubgroup k) :
    Algebra (exponentialSubgroupAlgebra H) exponentialAlgebra :=
  (exponentialSubgroupToAlgebra H).toRingHom.toAlgebra

/-- Coset monomials also give a basis for the full coefficient algebra. -/
theorem exponentialSubgroupFullExtension_free (H : AddSubgroup k) :
    @Module.Free (exponentialSubgroupAlgebra H) exponentialAlgebra _ _
      (exponentialSubgroupFullExtension H).toModule := by
  letI : Algebra (exponentialSubgroupAlgebra H) exponentialAlgebra :=
    exponentialSubgroupFullExtension H
  apply free_of_coset_monomials H
    (exponentialSubgroupEquiv H exponentialIndependence).toRingEquiv
    algebraicExponentialGroupAlgebraEquiv.toRingEquiv
  intro p
  exact Subtype.ext rfl

/-- Divisibility of two elements of a lattice stage can be tested in the full coefficient ring. -/
theorem exponentialSubgroup_dvd_iff (H : AddSubgroup k) (a b : exponentialSubgroupAlgebra H) :
    exponentialSubgroupToAlgebra H a ∣ exponentialSubgroupToAlgebra H b ↔ a ∣ b := by
  let A := exponentialSubgroupAlgebra H
  letI : Algebra A exponentialAlgebra := exponentialSubgroupFullExtension H
  letI : Module A exponentialAlgebra := (exponentialSubgroupFullExtension H).toModule
  letI : Module.Free A exponentialAlgebra := exponentialSubgroupFullExtension_free H
  let j : A →+* exponentialAlgebra := algebraMap A exponentialAlgebra
  change j a ∣ j b ↔ a ∣ b
  constructor
  · intro h
    let I : Ideal A := Ideal.span {a}
    have hb : b ∈ (I.map j).comap j := by
      change j b ∈ (Ideal.span ({a} : Set A)).map j
      rw [Ideal.map_span, Set.image_singleton]
      exact Ideal.mem_span_singleton.mpr h
    have heq : (I.map j).comap j = I := I.comap_map_eq_self_of_faithfullyFlat
    rw [heq] at hb
    exact Ideal.mem_span_singleton.mp hb
  · exact map_dvd j

/-- A gcd computed in a finite lattice stage is a gcd in the full coefficient algebra. -/
theorem dvd_exponentialSubgroup_gcd_iff {H : AddSubgroup k} (hH : H.FG)
    [NormalizedGCDMonoid (exponentialSubgroupAlgebra H)]
    {ι : Type*} (s : Finset ι) (a : ι → exponentialSubgroupAlgebra H) (b : exponentialAlgebra) :
    b ∣ exponentialSubgroupToAlgebra H (s.gcd a) ↔
      ∀ i ∈ s, b ∣ exponentialSubgroupToAlgebra H (a i) := by
  classical
  constructor
  · intro hd i hi
    exact hd.trans (map_dvd (exponentialSubgroupToAlgebra H) (Finset.gcd_dvd (f := a) hi))
  · intro hd
    let a' (i : {i // i ∈ s}) := exponentialSubgroupToAlgebra H (a i)
    have hdiv : ∀ i, ∃ q : exponentialAlgebra, a' i = b * q := fun i => hd i i.property
    choose q hq using hdiv
    let z : Option {i // i ∈ s} → exponentialAlgebra := Option.elim' b q
    obtain ⟨T, hT, hz⟩ := exists_fg_exponentialSubgroupAlgebra z
    let J := H ⊔ T
    have hJ : J.FG := by
      obtain ⟨u, rfl⟩ := hH
      obtain ⟨v, rfl⟩ := hT
      refine ⟨u ∪ v, ?_⟩
      simp only [J, Finset.coe_union, AddSubgroup.closure_union]
    have hHT : H ≤ J := le_sup_left
    have hTJ : T ≤ J := le_sup_right
    let j := Subalgebra.inclusion (exponentialSubgroupAlgebra_mono hHT)
    let bJ : exponentialSubgroupAlgebra J :=
      ⟨b, exponentialSubgroupAlgebra_mono hTJ (hz none)⟩
    letI := exponentialSubgroup_factorial exponentialIndependence J hJ
    letI := (inferInstance : Nonempty (NormalizedGCDMonoid (exponentialSubgroupAlgebra J))).some
    have hdJ : bJ ∣ s.gcd (fun i => j (a i)) := Finset.dvd_gcd fun i hi => by
      refine ⟨⟨q ⟨i, hi⟩, exponentialSubgroupAlgebra_mono hTJ (hz (some ⟨i, hi⟩))⟩, ?_⟩
      apply Subtype.ext
      exact congrArg (fun c : exponentialAlgebra => (c : ℂ)) (hq ⟨i, hi⟩)
    have hp := exponentialSubgroup_gcd_map_associated hHT hH hJ s a
    exact map_dvd (exponentialSubgroupToAlgebra J) (hdJ.trans hp.dvd)

/-- Every finite family in the exponential coefficient algebra has a gcd. -/
theorem exists_exponential_finset_gcd {ι : Type*} (s : Finset ι) (a : ι → exponentialAlgebra) :
    ∃ d : exponentialAlgebra, ∀ b, b ∣ d ↔ ∀ i ∈ s, b ∣ a i := by
  classical
  obtain ⟨H, hH, ha⟩ := exists_fg_exponentialSubgroupAlgebra (fun i : {i // i ∈ s} => a i)
  let aH (i : ι) : exponentialSubgroupAlgebra H :=
    if hi : i ∈ s then ⟨a i, ha ⟨i, hi⟩⟩ else 0
  letI := exponentialSubgroup_factorial exponentialIndependence H hH
  letI := (inferInstance : Nonempty (NormalizedGCDMonoid (exponentialSubgroupAlgebra H))).some
  refine ⟨exponentialSubgroupToAlgebra H (s.gcd aH), fun b => ?_⟩
  rw [dvd_exponentialSubgroup_gcd_iff hH]
  constructor
  · intro h i hi
    simpa only [aH, dif_pos hi] using h i hi
  · intro h i hi
    simpa only [aH, dif_pos hi] using h i hi

end

end EValuesFactorization
