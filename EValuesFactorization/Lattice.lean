import EValuesFactorization.Values
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Finite support gives a common finitely generated exponent group for each finite family. -/

namespace EValuesFactorization

noncomputable section

section GroupAlgebra

variable {k G : Type*} [CommSemiring k] [AddGroup G]

/-- The additive group algebra of a subgroup, as a subalgebra of the ambient group algebra. -/
def addSubgroupAlgebra (H : AddSubgroup G) : Subalgebra k (AddMonoidAlgebra k G) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype).range

/-- A sum belongs to the subgroup algebra exactly when each exponent in its support does. -/
theorem mem_addSubgroupAlgebra_iff (H : AddSubgroup G) (p : AddMonoidAlgebra k G) :
    p ∈ addSubgroupAlgebra H ↔ (p.support : Set G) ⊆ H := by
  classical
  change (∃ q : AddMonoidAlgebra k H, Finsupp.mapDomain H.subtype q = p) ↔ _
  constructor
  · rintro ⟨q, rfl⟩
    rw [Finsupp.mapDomain_support_of_injective
      (show Function.Injective H.subtype from Subtype.val_injective)]
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact b.property
  · intro hp
    have hsub : Function.Injective H.subtype := Subtype.val_injective
    refine ⟨Finsupp.comapDomain H.subtype p hsub.injOn, ?_⟩
    apply Finsupp.mapDomain_comapDomain H.subtype hsub
    intro a ha
    exact ⟨⟨a, hp ha⟩, rfl⟩

theorem addSubgroupAlgebra_mono {H J : AddSubgroup G} (h : H ≤ J) :
    (addSubgroupAlgebra H : Subalgebra k (AddMonoidAlgebra k G)) ≤ addSubgroupAlgebra J := by
  intro p hp
  exact (mem_addSubgroupAlgebra_iff J p).mpr fun _ ha =>
    h ((mem_addSubgroupAlgebra_iff H p).mp hp ha)

/-- Each finite family of sums is supported on a common finitely generated subgroup. -/
theorem exists_fg_addSubgroupAlgebra {ι : Type*} [Finite ι] (p : ι → AddMonoidAlgebra k G) :
    ∃ H : AddSubgroup G, H.FG ∧ ∀ i, p i ∈ addSubgroupAlgebra H := by
  classical
  letI := Fintype.ofFinite ι
  let s : Finset G := Finset.univ.biUnion fun i => (p i).support
  refine ⟨AddSubgroup.closure (s : Set G), ⟨s, rfl⟩, ?_⟩
  intro i
  apply (mem_addSubgroupAlgebra_iff _ _).mpr
  intro a ha
  apply AddSubgroup.subset_closure
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩

end GroupAlgebra

/-- A finitely generated subgroup of a torsion-free additive commutative group
admits a finite integral basis. -/
theorem addSubgroup_exists_fin_basis {G : Type*} [AddCommGroup G] [NoZeroSMulDivisors ℤ G]
    (H : AddSubgroup G) (hH : H.FG) : ∃ n, Nonempty (Basis (Fin n) ℤ H) := by
  letI : Module.Finite ℤ H :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg H).mpr hH)
  letI : NoZeroSMulDivisors ℤ H :=
    ⟨fun h => (smul_eq_zero.mp (congrArg Subtype.val h)).imp id (fun hz => Subtype.ext hz)⟩
  exact ⟨Module.finrank ℤ H, ⟨Module.finBasis ℤ H⟩⟩

section ExponentialAlgebra

local notation "k" => WideE.AlgebraicComplex

/-- The exponential algebra using only exponents in the chosen subgroup. -/
def exponentialSubgroupAlgebra (H : AddSubgroup k) : Subalgebra k ℂ :=
  (exponentialEval.comp (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype)).range

local instance (H : AddSubgroup k) : Algebra k (exponentialSubgroupAlgebra H) :=
  (exponentialSubgroupAlgebra H).algebra

/-- Exponential independence identifies a stage with its additive group algebra. -/
def exponentialSubgroupEquiv (H : AddSubgroup k) (h : ExponentialIndependence) :
    AddMonoidAlgebra k H ≃ₐ[k] exponentialSubgroupAlgebra H := by
  have hmap : Function.Injective (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype) :=
    Finsupp.mapDomain_injective (show Function.Injective H.subtype from Subtype.val_injective)
  exact AlgEquiv.ofInjective (exponentialEval.comp (AddMonoidAlgebra.mapDomainAlgHom k k H.subtype))
    ((exponentialEval_injective h).comp hmap)

/-- A finitely generated exponential stage has a group-algebra model with
finitely many integral exponent coordinates. -/
theorem exponentialSubgroup_exists_integer_exponent_model (H : AddSubgroup k) (hH : H.FG)
    (h : ExponentialIndependence) :
    ∃ n : ℕ, Nonempty (AddMonoidAlgebra k (Fin n →₀ ℤ) ≃ₐ[k] exponentialSubgroupAlgebra H) := by
  letI : NoZeroSMulDivisors ℤ k := NoZeroSMulDivisors.int_of_charZero k k
  obtain ⟨n, ⟨b⟩⟩ := addSubgroup_exists_fin_basis H hH
  exact ⟨n, ⟨(AddMonoidAlgebra.domCongr k k b.repr.symm.toAddEquiv).trans
    (exponentialSubgroupEquiv H h)⟩⟩

theorem exponentialSubgroupAlgebra_le (H : AddSubgroup k) :
    exponentialSubgroupAlgebra H ≤ exponentialAlgebra := by
  rintro z ⟨p, rfl⟩
  exact ⟨AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p, rfl⟩

theorem exponentialSubgroupAlgebra_mono {H J : AddSubgroup k} (h : H ≤ J) :
    exponentialSubgroupAlgebra H ≤ exponentialSubgroupAlgebra J := by
  rintro z ⟨p, rfl⟩
  let q := AddMonoidAlgebra.mapDomainAlgHom k k H.subtype p
  have hq : q ∈ addSubgroupAlgebra J := addSubgroupAlgebra_mono h ⟨p, rfl⟩
  obtain ⟨r, hr⟩ := hq
  exact ⟨r, congrArg exponentialEval hr⟩

/-- A finite family in the exponential ring lies in a common exponential lattice algebra. -/
theorem exists_fg_exponentialSubgroupAlgebra {ι : Type*} [Finite ι]
    (z : ι → exponentialAlgebra) :
    ∃ H : AddSubgroup k, H.FG ∧ ∀ i, (z i : ℂ) ∈ exponentialSubgroupAlgebra H := by
  classical
  have hz : ∀ i, ∃ p : AddMonoidAlgebra k k, exponentialEval p = (z i : ℂ) :=
    fun i => (z i).property
  choose p hp using hz
  obtain ⟨H, hH, hm⟩ := exists_fg_addSubgroupAlgebra p
  refine ⟨H, hH, fun i => ?_⟩
  obtain ⟨q, hq⟩ := hm i
  exact ⟨q, (congrArg exponentialEval hq).trans (hp i)⟩

end ExponentialAlgebra

end

end EValuesFactorization
