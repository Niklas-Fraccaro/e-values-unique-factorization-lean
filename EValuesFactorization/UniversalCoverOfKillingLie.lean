import EValuesFactorization.DerivedAdjointConstantUnits
import EValuesFactorization.DerivedAdjointFactorialCover
import EValuesFactorization.UniversalFiniteHopfCover

/-! The simple ideals of a Killing Lie algebra inherit the same
nondegeneracy and therefore give actual universal finite covers. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra WideE
open scoped TensorProduct

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

section LieIdeals

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

private theorem killingForm_lieIdeal_eq (I : LieIdeal k L) (x y : I) :
    killingForm k I x y = killingForm k L x.val y.val := by
  let j : I →ₗ[k] L := I.incl.toLinearMap
  let d : L →ₗ[k] I :=
    (ad k L x.val).codRestrict I.toSubmodule (fun z => lie_mem_left k L I x.val z x.property)
  let u := ad k L y.val
  have hL : j.comp (d.comp u) = (ad k L x.val).comp u := rfl
  have hI : (d.comp u).comp j = (ad k I x).comp (ad k I y) := by
    ext z
    rfl
  rw [killingForm_apply_apply, killingForm_apply_apply, ← hI, ← hL]
  exact LinearMap.trace_comp_comm' _ _

omit [FiniteDimensional k L] in
private theorem killingForm_eq_zero_of_disjoint_lieIdeals
    (I J : LieIdeal k L) (h : Disjoint I J) (x : I) (y : J) :
    killingForm k L x.val y.val = 0 := by
  rw [killingForm_apply_apply]
  have hZero : (ad k L x.val).comp (ad k L y.val) = 0 := by
    ext z
    change ⁅x.val, ⁅y.val, z⁆⁆ = 0
    have hJ : ⁅y.val, z⁆ ∈ J := lie_mem_left k L J y.val z y.property
    have hIJ : ⁅x.val, ⁅y.val, z⁆⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left k L I x.val _ x.property, J.lie_mem hJ⟩
    exact (LieSubmodule.mem_bot _).mp (h.le_bot hIJ)
  rw [hZero, map_zero]

/-- Every complemented ideal of a finite-dimensional Killing Lie algebra
has nondegenerate Killing form. -/
theorem isKilling_of_complemented_lieIdeal [IsKilling k L] (I J : LieIdeal k L) (h : IsCompl I J) :
    IsKilling k I := by
  constructor
  apply eq_bot_iff.mpr
  intro x hx
  apply (LieSubmodule.mem_bot _).mpr
  apply Subtype.ext
  have hKer : x.val ∈ LinearMap.ker (killingForm k L) := by
    apply LinearMap.mem_ker.mpr
    ext y
    have hy : y ∈ I ⊔ J := h.sup_eq_top.symm ▸ LieSubmodule.mem_top y
    obtain ⟨a, ha, b, hb, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp hy
    have hA : killingForm k L x.val a = 0 := by
      rw [← killingForm_lieIdeal_eq I x ⟨a, ha⟩]
      have h' := (LieIdeal.mem_killingCompl k I (⊤ : LieIdeal k I)).mp hx
        (⟨a, ha⟩ : I) (LieSubmodule.mem_top _)
      exact (LieModule.traceForm_comm k I I x ⟨a, ha⟩).trans h'
    have hB : killingForm k L x.val b = 0 := killingForm_eq_zero_of_disjoint_lieIdeals I J h.disjoint x ⟨b, hb⟩
    change killingForm k L x.val (a + b) = 0
    rw [map_add, hA, hB, add_zero]
  rw [IsKilling.ker_killingForm_eq_bot] at hKer
  exact (Submodule.mem_bot k).mp hKer

end LieIdeals

variable {k H : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [IsKilling k (hopfInvariantDerivations k H)]

/-- A finite-type integral Hopf algebra with Killing Lie algebra has a universal finite
cover that is factorial over the ground field and over every extension field. -/
theorem exists_geometricallyFactorialUniversalFiniteHopfCover_of_killingLie :
    ∃ (B : Type) (R : CommRing B),
      letI : CommRing B := R
      ∃ (hopf : HopfAlgebra k B) (hDom : IsDomain B),
        letI : HopfAlgebra k B := hopf
        letI : IsDomain B := hDom
        Algebra.FiniteType k B ∧ UniqueFactorizationMonoid B ∧
          (∀ (K : Type) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] B)) ∧
          ∃ j : H →ₐc[k] B, IsUniversalFiniteHopfCover j := by
  obtain ⟨B, R, hopf, hDom, hFT, j, hj, hFin, _, hUFD⟩ :=
    exists_finiteEtaleFactorialCover_of_killingLie (k := k) (H := H)
  letI : CommRing B := R
  letI : HopfAlgebra k B := hopf
  letI : IsDomain B := hDom
  letI : Algebra.FiniteType k B := hFT
  let e := Algebra.TensorProduct.lid k B
  letI : IsDomain (k ⊗[k] B) := Function.Injective.isDomain e.toRingHom e.injective
  letI : UniqueFactorizationMonoid B :=
    e.toMulEquiv.uniqueFactorizationMonoid (hUFD k)
  letI := hopfCotangent_finiteDimensional k H
  letI : FiniteDimensional k (hopfInvariantDerivations k H) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := H)).finiteDimensional
  exact ⟨B, R, hopf, hDom, hFT, inferInstance, hUFD, j, isUniversalFiniteHopfCover_of_factorial j hj hFin
    (constantUnits_of_perfectHopfLie (derivedSeries_eq_top_of_semisimple (k := k)))⟩

/-- A factorial universal finite cover with its original coordinate inclusion. -/
theorem exists_universalFiniteHopfCover_of_killingLie :
    ∃ (B : Type) (R : CommRing B),
      letI : CommRing B := R
      ∃ (hopf : HopfAlgebra k B) (hDom : IsDomain B),
        letI : HopfAlgebra k B := hopf
        letI : IsDomain B := hDom
        Algebra.FiniteType k B ∧ UniqueFactorizationMonoid B ∧
          ∃ j : H →ₐc[k] B, IsUniversalFiniteHopfCover j := by
  obtain ⟨B, R, hopf, hDom, hFT, hUFD, _, j, hj⟩ :=
    exists_geometricallyFactorialUniversalFiniteHopfCover_of_killingLie (k := k) (H := H)
  exact ⟨B, R, hopf, hDom, hFT, hUFD, j, hj⟩

end

end EValuesFactorization
