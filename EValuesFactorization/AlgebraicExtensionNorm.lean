import EValuesFactorization.FiniteExtensionNorm
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.IsPowMulFaithful
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Compatible finite-extension norms define the norm on an algebraic extension. -/

noncomputable section

namespace EValuesFactorization

open scoped BigOperators

universe u v

variable {K : Type u} {L : Type v} [NontriviallyNormedField K] [Field L] [Algebra K L]

variable [CompleteSpace K] in
private theorem mulAlgebraNorm_bounded [FiniteDimensional K L] (f g : MulAlgebraNorm K L) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ x : L, f x ≤ C * g x := by
  letI : NormedRing L := g.toMulRingNorm.toRingNorm.toNormedRing
  letI : NormedAlgebra K L := { (inferInstance : Algebra K L) with
    norm_smul_le := fun c x => (g.smul' c x).le }
  let b := Module.finBasis K L
  let coord i := (b.coord i).toContinuousLinearMap
  let C := ∑ i, ‖coord i‖ * f (b i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (apply_nonneg f _)
  refine ⟨C + 1, by positivity, fun x => ?_⟩
  have hUpper : f x ≤ C * g x := calc
    f x = f (∑ i, b.repr x i • b i) := congrArg f (b.sum_repr x).symm
    _ ≤ ∑ i, f (b.repr x i • b i) :=
      Finset.le_sum_of_subadditive f (map_zero f) (map_add_le_add f) _ _
    _ ≤ ∑ i, (‖coord i‖ * f (b i)) * g x := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul_eq_mul, mul_right_comm]
      have hCoord : ‖b.repr x i‖ ≤ ‖coord i‖ * g x := (coord i).le_opNorm x
      exact mul_le_mul_of_nonneg_right hCoord (apply_nonneg f _)
    _ = C * g x := (Finset.sum_mul ..).symm
  exact hUpper.trans (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg g x))

/-- Two multiplicative extensions of the norm to a finite field extension agree. -/
theorem mulAlgebraNorm_eq_of_finiteDimensional [CompleteSpace K] [FiniteDimensional K L]
    (f g : MulAlgebraNorm K L) :
    f = g :=
  eq_seminorms (fun x n _ => map_pow f x n) (fun x n _ => map_pow g x n)
    (mulAlgebraNorm_bounded f g) (mulAlgebraNorm_bounded g f)

variable [IsUltrametricDist K] [ProperSpace K]

private def pullbackMulAlgebraNorm {A : Type*} [Field A] [Algebra K A]
    (f : MulAlgebraNorm K L) (i : A →ₐ[K] L) : MulAlgebraNorm K A where
  toFun x := f (i x)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  add_le' x y := by simpa only [map_add] using map_add_le_add f (i x) (i y)
  neg' x := by simp
  eq_zero_of_map_eq_zero' x hx := i.injective ((eq_zero_of_map_eq_zero f hx).trans (map_zero i).symm)
  smul' c x := by rw [map_smul, map_smul_eq_mul]

private theorem finiteExtensionMulAlgebraNorm_map {A : Type*} [Field A] [Algebra K A]
    [FiniteDimensional K A] [FiniteDimensional K L] (i : A →ₐ[K] L) (x : A) :
    finiteExtensionMulAlgebraNorm (K := K) (L := L) (i x) =
      finiteExtensionMulAlgebraNorm (K := K) (L := A) x := by
  exact DFunLike.congr_fun (mulAlgebraNorm_eq_of_finiteDimensional
    (pullbackMulAlgebraNorm (finiteExtensionMulAlgebraNorm (K := K) (L := L)) i) _) x

variable [Algebra.IsAlgebraic K L]

private def singleField (x : L) : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)

private instance singleFieldFinite (x : L) : FiniteDimensional K (singleField (K := K) x) :=
  IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)

omit [IsUltrametricDist K] [ProperSpace K] [Algebra.IsAlgebraic K L] in
private theorem mem_singleField (x : L) : x ∈ singleField (K := K) x :=
  IntermediateField.subset_adjoin K _ (Set.mem_singleton x)

private def algebraicExtensionNorm (x : L) : ℝ :=
  finiteExtensionMulAlgebraNorm (K := K) (L := singleField (K := K) x) ⟨x, mem_singleField x⟩

private theorem algebraicExtensionNorm_eq (F : IntermediateField K L) [FiniteDimensional K F] (x : F) :
    algebraicExtensionNorm (K := K) (x : L) = finiteExtensionMulAlgebraNorm (K := K) (L := F) x := by
  have hLe : singleField (K := K) (x : L) ≤ F :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.property)
  exact (finiteExtensionMulAlgebraNorm_map (IntermediateField.inclusion hLe) ⟨x, mem_singleField _⟩).symm

private theorem algebraicExtensionNorm_eq₂ (x y : L)
    (op : ∀ (F : Type v) [Field F], F → F → F)
    (hop : ∀ (F : IntermediateField K L) (a b : F), ((op F a b : F) : L) = op L a b)
    (r : ℝ → ℝ → ℝ)
    (hr : ∀ (F : IntermediateField K L) [FiniteDimensional K F] (a b : F),
      finiteExtensionMulAlgebraNorm (K := K) (op F a b) ≤
        r (finiteExtensionMulAlgebraNorm (K := K) a) (finiteExtensionMulAlgebraNorm (K := K) b)) :
    algebraicExtensionNorm (K := K) (op L x y) ≤
      r (algebraicExtensionNorm (K := K) x) (algebraicExtensionNorm (K := K) y) := by
  let F := singleField (K := K) x ⊔ singleField (K := K) y
  let a : F := ⟨x, (show singleField (K := K) x ≤ F from le_sup_left) (mem_singleField x)⟩
  let b : F := ⟨y, (show singleField (K := K) y ≤ F from le_sup_right) (mem_singleField y)⟩
  rw [← show (a : L) = x from rfl, ← show (b : L) = y from rfl,
    ← hop F, algebraicExtensionNorm_eq, algebraicExtensionNorm_eq, algebraicExtensionNorm_eq]
  exact hr F a b

/-- The ultrametric norm on an algebraic extension of a proper nonarchimedean field. -/
def algebraicExtensionAbsoluteValue : AbsoluteValue L ℝ where
  toFun := algebraicExtensionNorm (K := K)
  map_mul' x y := by
    let F := singleField (K := K) x ⊔ singleField (K := K) y
    let a : F := ⟨x, (show singleField (K := K) x ≤ F from le_sup_left) (mem_singleField x)⟩
    let b : F := ⟨y, (show singleField (K := K) y ≤ F from le_sup_right) (mem_singleField y)⟩
    change algebraicExtensionNorm (K := K) ((a * b : F) : L) =
      algebraicExtensionNorm (K := K) (a : L) * algebraicExtensionNorm (K := K) (b : L)
    simp only [algebraicExtensionNorm_eq, map_mul]
  nonneg' x := apply_nonneg _ _
  eq_zero' x := by
    constructor
    · intro hx
      exact congrArg Subtype.val (eq_zero_of_map_eq_zero (finiteExtensionMulAlgebraNorm
        (K := K) (L := singleField (K := K) x)) hx)
    · rintro rfl
      have h := algebraicExtensionNorm_eq (K := K) (⊥ : IntermediateField K L) 0
      simpa only [ZeroMemClass.coe_zero, map_zero] using h
  add_le' x y := algebraicExtensionNorm_eq₂ x y (fun _ _ => (· + ·)) (fun _ _ _ => rfl)
    (· + ·) (fun _ _ a b => map_add_le_add _ a b)

theorem algebraicExtensionAbsoluteValue_algebraMap (a : K) :
    (algebraicExtensionAbsoluteValue (K := K)) (algebraMap K L a) = ‖a‖ := by
  let F : IntermediateField K L := ⊥
  change algebraicExtensionNorm (K := K) ((algebraMap K F a : F) : L) = ‖a‖
  rw [algebraicExtensionNorm_eq, MulAlgebraNorm.extends_norm]

theorem algebraicExtensionAbsoluteValue_isNonarchimedean :
    IsNonarchimedean (⇑(algebraicExtensionAbsoluteValue (K := K) (L := L))) := by
  intro x y
  apply algebraicExtensionNorm_eq₂ x y (fun _ _ => (· + ·)) (fun _ _ _ => rfl) max
  intro F hF a b
  exact (Classical.choose_spec (exists_mulAlgebraNorm_of_finiteDimensional (K := K) (L := F))) a b

/-- A nontrivial normed-field structure on the original algebraic extension. -/
def algebraicExtensionNormedField : NontriviallyNormedField L := by
  letI : NormedField L := (algebraicExtensionAbsoluteValue (K := K) (L := L)).toNormedField
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
  refine ⟨algebraMap K L a, ?_, ?_⟩
  · intro h
    exact (norm_pos_iff.mp (zero_lt_one.trans ha)) ((algebraMap K L).injective (h.trans (map_zero (algebraMap K L)).symm))
  · change (algebraicExtensionAbsoluteValue (K := K)) (algebraMap K L a) ≠ 1
    rw [algebraicExtensionAbsoluteValue_algebraMap]
    exact ha.ne'

/-- The coefficient inclusion extends isometrically to the algebraic extension. -/
def algebraicExtensionNormedAlgebra :
    letI := algebraicExtensionNormedField (K := K) (L := L)
    NormedAlgebra K L := by
  letI := algebraicExtensionNormedField (K := K) (L := L)
  refine { (inferInstance : Algebra K L) with norm_smul_le := fun a x => ?_ }
  rw [Algebra.smul_def, norm_mul]
  exact le_of_eq (congrArg (· * ‖x‖) (algebraicExtensionAbsoluteValue_algebraMap a))

theorem algebraicExtension_isUltrametricDist :
    letI := algebraicExtensionNormedField (K := K) (L := L)
    IsUltrametricDist L := by
  letI := algebraicExtensionNormedField (K := K) (L := L)
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (algebraicExtensionAbsoluteValue_isNonarchimedean (K := K))

end EValuesFactorization
