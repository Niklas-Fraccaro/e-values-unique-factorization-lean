import EValuesFactorization.NumberFieldPadicNorm
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Complete each actual finite place in the rational p-adic normalization. -/

noncomputable section

open NumberField
open AbsoluteValue.Completion

namespace EValuesFactorization

private def rationalPadicAbsoluteValue (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ ℝ where
  toFun x := ‖(x : ℚ_[p])‖
  map_mul' x y := by rw [Rat.cast_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := norm_eq_zero.trans Rat.cast_eq_zero
  add_le' x y := by rw [Rat.cast_add]; exact norm_add_le _ _

private def rationalPadicCast (p : ℕ) [Fact p.Prime] :
    WithAbs (rationalPadicAbsoluteValue p) →+* ℚ_[p] :=
  Rat.castHom _

private def rationalPadicCompletionMap (p : ℕ) [Fact p.Prime] :
    (rationalPadicAbsoluteValue p).Completion →+* ℚ_[p] :=
  extensionEmbedding_of_comp (f := rationalPadicCast p) (fun _ => rfl)

private theorem rationalPadicCompletionMap_isometry (p : ℕ) [Fact p.Prime] :
    Isometry (rationalPadicCompletionMap p) :=
  isometry_extensionEmbedding_of_comp (f := rationalPadicCast p) (fun _ => rfl)

private theorem rationalPadicCompletionMap_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (rationalPadicCompletionMap p) := by
  have hClosed : IsClosed (Set.range (rationalPadicCompletionMap p)) :=
    (rationalPadicCompletionMap_isometry p).isClosedEmbedding.isClosed_range
  have hDense : DenseRange (fun q : ℚ => (q : ℚ_[p])) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq⟩ := Padic.rat_dense p x hε
    exact ⟨q, ⟨q, rfl⟩, by simpa only [dist_eq_norm] using hq⟩
  have hSub : Set.range (fun q : ℚ => (q : ℚ_[p])) ⊆ Set.range (rationalPadicCompletionMap p) := by
    rintro _ ⟨q, rfl⟩
    let q' : WithAbs (rationalPadicAbsoluteValue p) :=
      (WithAbs.equiv (rationalPadicAbsoluteValue p)).symm q
    refine ⟨(q' : UniformSpace.Completion (WithAbs (rationalPadicAbsoluteValue p))), ?_⟩
    exact extensionEmbedding_of_comp_coe (v := rationalPadicAbsoluteValue p)
      (f := rationalPadicCast p) (fun _ => rfl) q
  intro x
  exact (hClosed.closure_subset_iff.mpr hSub) (hDense x)

private def rationalPadicCompletionEquiv (p : ℕ) [Fact p.Prime] :
    (rationalPadicAbsoluteValue p).Completion ≃+* ℚ_[p] :=
  RingEquiv.ofBijective (rationalPadicCompletionMap p)
    ⟨(rationalPadicCompletionMap_isometry p).injective, rationalPadicCompletionMap_surjective p⟩

private theorem rationalPadicCompletionEquiv_symm_isometry (p : ℕ) [Fact p.Prime] :
    Isometry (rationalPadicCompletionEquiv p).symm := by
  apply Isometry.of_dist_eq
  intro x y
  have h := (rationalPadicCompletionMap_isometry p).dist_eq
    ((rationalPadicCompletionEquiv p).symm x) ((rationalPadicCompletionEquiv p).symm y)
  change dist (rationalPadicCompletionEquiv p ((rationalPadicCompletionEquiv p).symm x))
    (rationalPadicCompletionEquiv p ((rationalPadicCompletionEquiv p).symm y)) = _ at h
  simpa only [RingEquiv.apply_symm_apply] using h.symm

variable {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)

local notation "pᵥ" => finitePlaceRationalPrime v

/-- The completion at the absolute value extending the rational p-adic norm. -/
abbrev FinitePlacePadicCompletion :=
  (finitePlacePadicAbsoluteValue v).Completion

/-- The canonical embedding of the number field into the normalized completion. -/
def finitePlacePadicEmbedding : K →+* FinitePlacePadicCompletion v :=
  UniformSpace.Completion.coeRingHom (α := WithAbs (finitePlacePadicAbsoluteValue v))

@[simp]
theorem norm_finitePlacePadicEmbedding (x : K) :
    ‖finitePlacePadicEmbedding v x‖ = finitePlacePadicAbsoluteValue v x := by
  exact UniformSpace.Completion.norm_coe (E := WithAbs (finitePlacePadicAbsoluteValue v))
    ((WithAbs.equiv (finitePlacePadicAbsoluteValue v)).symm x)

/-- The completion embedding preserves the unit ball of the original finite place. -/
theorem norm_finitePlacePadicEmbedding_le_one_iff (x : K) :
    ‖finitePlacePadicEmbedding v x‖ ≤ 1 ↔ v x ≤ 1 := by
  rw [norm_finitePlacePadicEmbedding, finitePlacePadicAbsoluteValue_le_one_iff]

theorem denseRange_finitePlacePadicEmbedding : DenseRange (finitePlacePadicEmbedding v) := by
  intro x
  let e := WithAbs.equiv (finitePlacePadicAbsoluteValue v)
  have hRange : Set.range (finitePlacePadicEmbedding v) =
      Set.range ((↑) : WithAbs (finitePlacePadicAbsoluteValue v) → FinitePlacePadicCompletion v) := by
    ext y
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e y, rfl⟩
  rw [hRange]
  exact UniformSpace.Completion.denseRange_coe x

instance finitePlacePadicCompletion_nontriviallyNormedField :
    NontriviallyNormedField (FinitePlacePadicCompletion v) where
  non_trivial := by
    refine ⟨(finitePlacePadicEmbedding v (pᵥ : K))⁻¹, ?_⟩
    rw [norm_inv, norm_finitePlacePadicEmbedding, finitePlacePadicAbsoluteValue_prime, inv_inv]
    exact_mod_cast (finitePlaceRationalPrime_prime v).one_lt

instance finitePlacePadicCompletion_isUltrametricDist :
    IsUltrametricDist (FinitePlacePadicCompletion v) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      simpa only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        WithAbs.norm_eq_abv, map_add] using finitePlacePadicAbsoluteValue_add_le_max v
          (WithAbs.equiv (finitePlacePadicAbsoluteValue v) a) (WithAbs.equiv (finitePlacePadicAbsoluteValue v) b)

private def rationalCastToPlace :
    WithAbs (rationalPadicAbsoluteValue pᵥ) →+* FinitePlacePadicCompletion v :=
  (finitePlacePadicEmbedding v).comp (Rat.castHom K)

private theorem norm_rationalCastToPlace (x : WithAbs (rationalPadicAbsoluteValue pᵥ)) :
    ‖rationalCastToPlace v x‖ = rationalPadicAbsoluteValue pᵥ x := by
  let q := WithAbs.equiv (rationalPadicAbsoluteValue pᵥ) x
  change ‖finitePlacePadicEmbedding v (q : K)‖ = ‖(q : ℚ_[pᵥ])‖
  rw [norm_finitePlacePadicEmbedding, finitePlacePadicAbsoluteValue_ratCast]

/-- The canonical isometric p-adic scalar map into the normalized completion. -/
def padicToFinitePlaceCompletion : ℚ_[pᵥ] →+* FinitePlacePadicCompletion v :=
  (extensionEmbedding_of_comp (norm_rationalCastToPlace v)).comp
    (rationalPadicCompletionEquiv pᵥ).symm.toRingHom

theorem isometry_padicToFinitePlaceCompletion : Isometry (padicToFinitePlaceCompletion v) :=
  (isometry_extensionEmbedding_of_comp (norm_rationalCastToPlace v)).comp
    (rationalPadicCompletionEquiv_symm_isometry pᵥ)

instance finitePlacePadicCompletion_normedAlgebra :
    NormedAlgebra ℚ_[pᵥ] (FinitePlacePadicCompletion v) where
  toAlgebra := (padicToFinitePlaceCompletion v).toAlgebra
  norm_smul_le x y := by
    change ‖padicToFinitePlaceCompletion v x * y‖ ≤ ‖x‖ * ‖y‖
    have h := (isometry_padicToFinitePlaceCompletion v).dist_eq x 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    rw [norm_mul, h]

instance finitePlacePadicCompletion_charZero : CharZero (FinitePlacePadicCompletion v) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[pᵥ] (FinitePlacePadicCompletion v)).injective

/-- The completed number field is finite-dimensional over its rational
p-adic scalars. -/
instance finitePlacePadicCompletion_finiteDimensional :
    FiniteDimensional ℚ_[pᵥ] (FinitePlacePadicCompletion v) := by
  let B := Module.finBasis ℚ K
  let S := Submodule.span ℚ_[pᵥ] (Set.range (fun i => finitePlacePadicEmbedding v (B i)))
  haveI : FiniteDimensional ℚ_[pᵥ] S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hClosed : IsClosed (S : Set (FinitePlacePadicCompletion v)) := S.closed_of_finiteDimensional
  have hMap (q : ℚ) (x : K) :
      finitePlacePadicEmbedding v (q • x) = (q : ℚ_[pᵥ]) • finitePlacePadicEmbedding v x := by
    have hq : (algebraMap ℚ K) q = (q : K) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
    rw [Algebra.smul_def, Algebra.smul_def, hq, map_mul, map_ratCast, map_ratCast]
  have hSub : Set.range (finitePlacePadicEmbedding v) ⊆ S := by
    rintro _ ⟨x, rfl⟩
    rw [← B.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [hMap]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hTop : S = ⊤ := by
    apply top_unique
    intro x _
    exact (hClosed.closure_subset_iff.mpr hSub) (denseRange_finitePlacePadicEmbedding v x)
  haveI : FiniteDimensional ℚ_[pᵥ] (⊤ : Submodule ℚ_[pᵥ] (FinitePlacePadicCompletion v)) :=
    hTop ▸ inferInstanceAs (FiniteDimensional ℚ_[pᵥ] S)
  exact Module.Finite.of_surjective _ (Submodule.topEquiv (R := ℚ_[pᵥ])
    (M := FinitePlacePadicCompletion v)).surjective

end EValuesFactorization
