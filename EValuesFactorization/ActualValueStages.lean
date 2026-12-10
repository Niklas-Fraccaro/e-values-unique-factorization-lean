import EValuesFactorization.FiniteValueCoordinateStages
import EValuesFactorization.LatticeSmooth
import EValuesFactorization.ValueTensorStages
import Mathlib.Data.Finset.Preimage

/-! The embedded stages obtained by cutting the exponential lattice, polynomial variables,
and semisimple factors of a single chart for the value ring. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B₀" => exponentialAlgebra

local instance actualStagesCoefficientAlgebra : Algebra k₀ B₀ := exponentialAlgebra.algebra
local instance actualStagesCoefficientModule : Module k₀ B₀ := exponentialAlgebra.algebra.toModule
local instance actualStagesLatticeAlgebra (H : AddSubgroup k₀) :
    Algebra k₀ (exponentialSubgroupAlgebra H) := (exponentialSubgroupAlgebra H).algebra

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1700000

/-- The ground-field version of the value ring chart with its three tensor factors. -/
abbrev ValueStageChart (k B A C J : Type) [Field k] [CommRing B] [CommRing A] [CommRing C]
    [Algebra k B] [Algebra k A] [Algebra k C] :=
  (B ⊗[k] (MvPolynomial J k ⊗[k] C)) ≃ₐ[k] A

section ChartMap

variable {k B A C L D : Type} [Field k] [CommRing B] [CommRing A] [CommRing C] [CommRing L] [CommRing D]
  [Algebra k B] [Algebra k A] [Algebra k C] [Algebra k L] [Algebra k D]

private def tensorChartMap (e : (B ⊗[k] C) ≃ₐ[k] A) (j : L →ₐ[k] B) (q : D →ₐ[k] C) :
    (L ⊗[k] D) →ₐ[k] A :=
  e.toAlgHom.comp (Algebra.TensorProduct.map j q)

private def stageRangeEquiv (j : L →ₐ[k] B) (hj : Injective j) (q : D →ₐ[k] C) (hq : Injective q) :
    (L ⊗[k] D) ≃ₐ[k] (j.range ⊗[k] q.range) :=
  Algebra.TensorProduct.congr (AlgEquiv.ofInjective j hj) (AlgEquiv.ofInjective q hq)

private theorem tensorChartMap_viaRanges (e : (B ⊗[k] C) ≃ₐ[k] A)
    (j : L →ₐ[k] B) (hj : Injective j) (q : D →ₐ[k] C) (hq : Injective q) :
    tensorChartMap e j q = e.toAlgHom.comp
      ((finiteTensorStageMap j.range q.range).comp (stageRangeEquiv j hj q hq).toAlgHom) :=
  Algebra.TensorProduct.ext' (fun _ _ => rfl)

private theorem tensorChartMap_injective (e : (B ⊗[k] C) ≃ₐ[k] A)
    (j : L →ₐ[k] B) (hj : Injective j) (q : D →ₐ[k] C) (hq : Injective q) :
    Injective (tensorChartMap e j q) := by
  rw [tensorChartMap_viaRanges e j hj q hq]
  exact e.injective.comp ((finiteTensorStageMap_injective _ _).comp (stageRangeEquiv j hj q hq).injective)

private theorem tensorChartMap_comp (e : (B ⊗[k] C) ≃ₐ[k] A)
    {L' D' : Type} [CommRing L'] [CommRing D'] [Algebra k L'] [Algebra k D']
    (j : L' →ₐ[k] B) (i : L →ₐ[k] L') (q : D' →ₐ[k] C) (p : D →ₐ[k] D') (q' : D →ₐ[k] C)
    (h : q.comp p = q') :
    (tensorChartMap e j q).comp (Algebra.TensorProduct.map i p) = tensorChartMap e (j.comp i) q' := by
  unfold tensorChartMap
  rw [AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, h]

private theorem tensorChartMap_cover (e : (B ⊗[k] C) ≃ₐ[k] A) {L D : ℕ → Type}
    [∀ n, CommRing (L n)] [∀ n, Algebra k (L n)] [∀ n, CommRing (D n)] [∀ n, Algebra k (D n)]
    (j : ∀ n, L n →ₐ[k] B) (q : ∀ n, D n →ₐ[k] C)
    (hj : ∀ n, Injective (j n)) (hq : ∀ n, Injective (q n))
    (hjMono : Monotone fun n => (j n).range) (hqMono : Monotone fun n => (q n).range)
    (hjCover : ∀ x : B, ∃ n, x ∈ (j n).range) (hqCover : ∀ y : C, ∃ n, y ∈ (q n).range)
    (a : A) : ∃ n, a ∈ (tensorChartMap e (j n) (q n)).range := by
  obtain ⟨n, x, hx⟩ := finiteTensorStageMap_cover (fun n => (j n).range) (fun n => (q n).range)
    hjMono hqMono hjCover hqCover (e.symm a)
  let p := stageRangeEquiv (j n) (hj n) (q n) (hq n)
  refine ⟨n, p.symm x, ?_⟩
  rw [tensorChartMap_viaRanges e (j n) (hj n) (q n) (hq n)]
  change e (finiteTensorStageMap (j n).range (q n).range (p (p.symm x))) = a
  rw [p.apply_symm_apply, hx, e.apply_symm_apply]

end ChartMap

section CoordinateChart

variable {k B A C L J I : Type} [Field k] [CommRing B] [CommRing A] [CommRing C] [CommRing L]
  [Algebra k B] [Algebra k A] [Algebra k C] [Algebra k L]

/-- The polynomial and group coordinate algebra on the specified finite supports. -/
abbrev finiteValueCoordinateAlgebra (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) :=
  MvPolynomial s k ⊗[k] (⨂[k] i : t, F i.val)

private def ValueStageChart.stageMap (e : ValueStageChart k B A C J) (j : L →ₐ[k] B)
    (F : I → Subalgebra k C) (s : Finset J) (t : Finset I) : (L ⊗[k] finiteValueCoordinateAlgebra F s t) →ₐ[k] A :=
  tensorChartMap (C := MvPolynomial J k ⊗[k] C) (D := finiteValueCoordinateAlgebra F s t) e j
    (finiteValueCoordinateMap F s t)

private theorem ValueStageChart.stageMap_injective (e : ValueStageChart k B A C J)
    (j : L →ₐ[k] B) (hj : Injective j) (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : Finset J) (t : Finset I) : Injective (e.stageMap j F s t) :=
  tensorChartMap_injective (C := MvPolynomial J k ⊗[k] C) (D := finiteValueCoordinateAlgebra F s t) e j hj
    (finiteValueCoordinateMap F s t) (finiteValueCoordinateMap_injective F hF s t)

/-- Include the coordinate algebras with the given coefficient map and both support inclusions. -/
abbrev finiteValueStageInclusion {L' : Type} [CommRing L'] [Algebra k L'] (i : L →ₐ[k] L')
    (F : I → Subalgebra k C) {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :=
  Algebra.TensorProduct.map i
    (Algebra.TensorProduct.map (MvPolynomial.rename (R := k) (fun u : s => (⟨u.val, hs u.property⟩ : s')))
      (finiteSupportInclusion F ht))

private theorem ValueStageChart.stageMap_comp (e : ValueStageChart k B A C J)
    {L' : Type} [CommRing L'] [Algebra k L'] (j : L' →ₐ[k] B) (i : L →ₐ[k] L')
    (F : I → Subalgebra k C) {s s' : Finset J} {t t' : Finset I} (hs : s ⊆ s') (ht : t ⊆ t') :
    (e.stageMap j F s' t').comp (finiteValueStageInclusion i F hs ht) = e.stageMap (j.comp i) F s t :=
  tensorChartMap_comp (C := MvPolynomial J k ⊗[k] C) (D := finiteValueCoordinateAlgebra F s t) (D' := finiteValueCoordinateAlgebra F s' t')
    e j i _ _ _ (finiteValueCoordinateMap_comp F hs ht)

private theorem ValueStageChart.stageMap_cover (e : ValueStageChart k B A C J)
    {L : ℕ → Type} [∀ n, CommRing (L n)] [∀ n, Algebra k (L n)] (j : ∀ n, L n →ₐ[k] B)
    (hj : ∀ n, Injective (j n)) (hjMono : Monotone fun n => (j n).range)
    (hjCover : ∀ x : B, ∃ n, x ∈ (j n).range)
    (F : I → Subalgebra k C) (hF : IsFiniteSupportTensor F)
    (s : ℕ → Finset J) (t : ℕ → Finset I) (hs : Monotone s) (ht : Monotone t)
    (hJ : ∀ u : Finset J, ∃ n, u ⊆ s n) (hI : ∀ u : Finset I, ∃ n, u ⊆ t n)
    (a : A) : ∃ n, a ∈ (e.stageMap (j n) F (s n) (t n)).range :=
  tensorChartMap_cover (C := MvPolynomial J k ⊗[k] C) (D := fun n => finiteValueCoordinateAlgebra F (s n) (t n))
    e j (fun n => finiteValueCoordinateMap F (s n) (t n)) hj
    (fun n => finiteValueCoordinateMap_injective F hF (s n) (t n)) hjMono
    (fun _ _ h => finiteValueCoordinateMap_range_mono F (hs h) (ht h)) hjCover
    (finiteValueCoordinateMap_cover F hF s t hs ht hJ hI) a

end CoordinateChart

private theorem exists_coordinateSupports (α : Type) [Countable α] :
    ∃ s : ℕ → Finset α, Monotone s ∧ s 0 = ∅ ∧ (∀ t : Finset α, ∃ n, t ⊆ s n) := by
  classical
  obtain ⟨f⟩ := countable_iff_nonempty_embedding.mp (inferInstance : Countable α)
  let s (n : ℕ) := (Finset.range n).preimage f f.injective.injOn
  have hm : Monotone s := fun _ _ h _ hx =>
    Finset.mem_preimage.mpr (Finset.range_mono h (Finset.mem_preimage.mp hx))
  refine ⟨s, hm, ?_, fun t => ?_⟩
  · ext x
    simp [s, Finset.mem_preimage]
  · induction t using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert x t _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max (f x + 1) n, Finset.insert_subset_iff.mpr ⟨?_, hn.trans (hm (le_max_right _ _))⟩⟩
      exact hm (le_max_left _ _) (Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _)))

variable {A C J I : Type} [CommRing A] [CommRing C] [Algebra k₀ C] [Algebra k₀ A]

/-- The finite model with its specified map into the value ring. -/
def finiteValueStageMap (e : ValueStageChart k₀ B₀ A C J)
    (F : I → Subalgebra k₀ C) (H : AddSubgroup k₀) (s : Finset J) (t : Finset I) :=
  ValueStageChart.stageMap (k := k₀) (B := B₀) (A := A) (C := C) (L := exponentialSubgroupAlgebra H)
    (J := J) (I := I) e (exponentialSubgroupToAlgebra H) F s t

theorem finiteValueStageMap_injective (e : ValueStageChart k₀ B₀ A C J)
    (F : I → Subalgebra k₀ C) (hF : IsFiniteSupportTensor F)
    (H : AddSubgroup k₀) (s : Finset J) (t : Finset I) : Injective (finiteValueStageMap e F H s t) :=
  ValueStageChart.stageMap_injective (k := k₀) (B := B₀) (A := A) (C := C)
    (L := exponentialSubgroupAlgebra H) e (exponentialSubgroupToAlgebra H)
    (Subalgebra.inclusion_injective _) F hF s t

/-- The inclusion of stages preserves each of the exponential, polynomial and factor coordinates. -/
theorem finiteValueStageMap_comp (e : ValueStageChart k₀ B₀ A C J)
    (F : I → Subalgebra k₀ C) {H H' : AddSubgroup k₀} {s s' : Finset J} {t t' : Finset I}
    (hH : H ≤ H') (hs : s ⊆ s') (ht : t ⊆ t') :
    (finiteValueStageMap e F H' s' t').comp
      (finiteValueStageInclusion (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono hH)) F hs ht) =
        finiteValueStageMap e F H s t :=
  ValueStageChart.stageMap_comp (k := k₀) (B := B₀) (A := A) (C := C)
    (L := exponentialSubgroupAlgebra H) (L' := exponentialSubgroupAlgebra H') e (exponentialSubgroupToAlgebra H')
    (Subalgebra.inclusion (exponentialSubgroupAlgebra_mono hH)) F hs ht

/-- A fixed sequence of finite charts exhausting the value ring, with initial lattice `ℤ · 1`
and with no polynomial variables or group factors at stage zero. -/
structure FiniteValueStageTower (e : ValueStageChart k₀ B₀ A C J)
    (F : I → Subalgebra k₀ C) where
  lattice : ℕ → AddSubgroup k₀
  polynomialSupport : ℕ → Finset J
  factors : ℕ → Finset I
  lattice_mono : Monotone lattice
  polynomialSupport_mono : Monotone polynomialSupport
  factors_mono : Monotone factors
  lattice_fg : ∀ n, (lattice n).FG
  lattice_cover : ∀ x : k₀, ∃ n, x ∈ lattice n
  polynomialSupport_cover : ∀ s : Finset J, ∃ n, s ⊆ polynomialSupport n
  factors_cover : ∀ t : Finset I, ∃ n, t ⊆ factors n
  lattice_zero : lattice 0 = AddSubgroup.closure {1}
  polynomialSupport_zero : polynomialSupport 0 = ∅
  factors_zero : factors 0 = ∅
  factor_tensor : IsFiniteSupportTensor F
  cover : ∀ a : A, ∃ n, a ∈ (finiteValueStageMap e F (lattice n) (polynomialSupport n) (factors n)).range

namespace FiniteValueStageTower

variable {e : ValueStageChart k₀ B₀ A C J} {F : I → Subalgebra k₀ C}

/-- The stage as a subalgebra in the original value ring. -/
abbrev stage (T : FiniteValueStageTower e F) (n : ℕ) : Subalgebra k₀ A :=
  (finiteValueStageMap e F (T.lattice n) (T.polynomialSupport n) (T.factors n)).range

theorem stage_mono (T : FiniteValueStageTower e F) : Monotone T.stage := by
  intro n m h _ hx
  obtain ⟨x, rfl⟩ := hx
  exact ⟨_, AlgHom.congr_fun
    (finiteValueStageMap_comp e F (T.lattice_mono h) (T.polynomialSupport_mono h) (T.factors_mono h)) x⟩

/-- The finite coordinate model identifies with the embedded stage by its original map. -/
def stageEquiv (T : FiniteValueStageTower e F) (n : ℕ) :=
  AlgEquiv.ofInjective (finiteValueStageMap e F (T.lattice n) (T.polynomialSupport n) (T.factors n))
    (finiteValueStageMap_injective e F T.factor_tensor _ _ _)

theorem exists_divided_lattice (T : FiniteValueStageTower e F) (n d : ℕ) (hd : 0 < d) :
    ∃ m ≥ n, dividedExponents (T.lattice n) d ≤ T.lattice m := by
  obtain ⟨j, hj⟩ := exists_exponentStage_of_divided T.lattice T.lattice_mono.directed_le
    T.lattice_cover (T.lattice_fg n) d hd
  exact ⟨max n j, le_max_left _ _, hj.trans (T.lattice_mono (le_max_right _ _))⟩

theorem exists_of_countable [Countable J] [Countable I] (hF : IsFiniteSupportTensor F) :
    Nonempty (FiniteValueStageTower e F) := by
  obtain ⟨Λ, hΛ, hfg, hΛcover, hΛzero⟩ := exists_exhaustion_exponentLattices
  obtain ⟨s, hs, hsz, hsc⟩ := exists_coordinateSupports J
  obtain ⟨t, ht, htz, htc⟩ := exists_coordinateSupports I
  refine ⟨⟨Λ, s, t, hΛ, hs, ht, hfg, hΛcover, hsc, htc, hΛzero, hsz, htz, hF, fun a => ?_⟩⟩
  exact ValueStageChart.stageMap_cover (k := k₀) (B := B₀) (A := A) (C := C)
    (L := fun n => exponentialSubgroupAlgebra (Λ n)) e
    (fun n => exponentialSubgroupToAlgebra (Λ n)) (fun _ => Subalgebra.inclusion_injective _)
    (fun _ _ h => coefficientLatticeStage_mono (hΛ h)) (coefficientLatticeStage_cover Λ hΛ hΛcover)
    F hF s t hs ht hsc htc a

end FiniteValueStageTower

end

end EValuesFactorization
