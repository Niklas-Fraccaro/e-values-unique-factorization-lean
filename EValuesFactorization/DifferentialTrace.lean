import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Derivation.Basic

/-! Differential compatibility of field trace and descent of antiderivatives. -/

namespace EValuesFactorization

noncomputable section

open scoped BigOperators

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L]
variable (δ : Derivation k K K) (D : Derivation k L L)
variable (hD : ∀ a : K, D (algebraMap K L a) = algebraMap K L (δ a))

include hD

section Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L)

/-- The coordinate matrix whose columns are the derivatives of the basis elements. -/
def basisDerivationMatrix : Matrix ι ι K := fun i j => b.repr (D (b j)) i

omit [DecidableEq ι] in
private theorem derivation_basis_expansion (y : L) :
    D y = ∑ j, ((δ (b.repr y j)) • b j + (b.repr y j) • D (b j)) := by
  calc
    D y = D (∑ j, b.repr y j • b j) := congrArg D (b.sum_repr y).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Algebra.smul_def]
      rw [D.leibniz, hD]
      simp only [smul_eq_mul]
      ring

private theorem repr_derivation (y : L) (i : ι) :
    b.repr (D y) i = δ (b.repr y i) +
      ∑ j, basisDerivationMatrix D b i j * b.repr y j := by
  let coord : L →ₗ[K] K := (Finsupp.lapply i).comp b.repr.toLinearMap
  have hcoord (z : L) : coord z = b.repr z i := rfl
  have h := congrArg coord (derivation_basis_expansion δ D hD b y)
  simp only [map_sum, map_add, map_smul, smul_eq_mul] at h
  simpa only [hcoord, Basis.repr_self_apply, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, basisDerivationMatrix, mul_comm] using h

/-- Differentiating the multiplication matrix adds the commutator with the basis derivative. -/
theorem derivation_leftMulMatrix (x : L) :
    (fun i j => δ (Algebra.leftMulMatrix b x i j) : Matrix ι ι K) =
      Algebra.leftMulMatrix b (D x) +
        Algebra.leftMulMatrix b x * basisDerivationMatrix D b -
          basisDerivationMatrix D b * Algebra.leftMulMatrix b x := by
  let A := Algebra.leftMulMatrix b x
  let C := basisDerivationMatrix D b
  ext i j
  have hAC : (A * C) i j = b.repr (x * D (b j)) i := by
    have h := congrFun (Algebra.leftMulMatrix_mulVec_repr b x (D (b j))) i
    exact h
  have hCA : b.repr (D (x * b j)) i = δ (A i j) + (C * A) i j := by
    simpa only [A, C, Matrix.mul_apply, Algebra.leftMulMatrix_eq_repr_mul] using
      repr_derivation δ D hD b (x * b j) i
  have hprod : b.repr (D (x * b j)) i = Algebra.leftMulMatrix b (D x) i j + (A * C) i j := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.add_apply, hAC,
      Algebra.leftMulMatrix_eq_repr_mul, mul_comm (b j) (D x), add_comm]
  change δ (A i j) = Algebra.leftMulMatrix b (D x) i j + (A * C) i j - (C * A) i j
  exact eq_sub_of_add_eq (hCA.symm.trans hprod)

include b in
/-- Field trace commutes with the compatible derivations, computed in an explicit basis. -/
theorem derivation_algebraTrace_of_basis (x : L) :
    δ (Algebra.trace K L x) = Algebra.trace K L (D x) := by
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b]
  calc
    δ (Matrix.trace (Algebra.leftMulMatrix b x)) =
        Matrix.trace (fun i j => δ (Algebra.leftMulMatrix b x i j)) := by
      simp only [Matrix.trace, Matrix.diag, map_sum]
    _ = Matrix.trace (Algebra.leftMulMatrix b (D x) +
          Algebra.leftMulMatrix b x * basisDerivationMatrix D b -
            basisDerivationMatrix D b * Algebra.leftMulMatrix b x) :=
      congrArg Matrix.trace (derivation_leftMulMatrix δ D hD b x)
    _ = _ := by
      rw [Matrix.trace_sub, Matrix.trace_add,
        Matrix.trace_mul_comm (Algebra.leftMulMatrix b x) (basisDerivationMatrix D b),
        add_sub_cancel_right]

end Basis

section FiniteExtension

variable [FiniteDimensional K L]

/-- Field trace commutes with compatible derivations on a finite field extension. -/
theorem derivation_algebraTrace (x : L) :
    δ (Algebra.trace K L x) = Algebra.trace K L (D x) :=
  derivation_algebraTrace_of_basis δ D hD (Module.finBasis K L) x

variable [CharZero K]

/-- The normalized trace sends an antiderivative of a base element to an antiderivative in the base. -/
theorem derivation_normalizedTrace_of_derivative {x : L} {a : K}
    (h : D x = algebraMap K L a) :
    δ ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) = a := by
  have hn : (Module.finrank K L : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos)
  have hconst : δ (Module.finrank K L : K)⁻¹ = 0 := by
    rw [δ.leibniz_inv, δ.map_natCast, smul_zero]
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hconst, mul_zero, add_zero,
    derivation_algebraTrace δ D hD, h, Algebra.trace_algebraMap,
    ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- An antiderivative of a base element in a finite extension descends to the base. -/
theorem exists_antiderivative_of_finiteExtension {x : L} {a : K}
    (h : D x = algebraMap K L a) : ∃ y : K, δ y = a :=
  ⟨_, derivation_normalizedTrace_of_derivative δ D hD h⟩

end FiniteExtension

/-- If the derivatives of generators lie in the field they generate, the whole field is stable. -/
theorem derivation_mem_intermediateAdjoin {s : Set L}
    (hs : ∀ x ∈ s, D x ∈ IntermediateField.adjoin K s)
    {x : L} (hx : x ∈ IntermediateField.adjoin K s) :
    D x ∈ IntermediateField.adjoin K s := by
  let F := IntermediateField.adjoin K s
  let G : IntermediateField K L :=
    { carrier := {y | y ∈ F ∧ D y ∈ F}
      zero_mem' := ⟨F.zero_mem, by rw [map_zero]; exact F.zero_mem⟩
      one_mem' := ⟨F.one_mem, by rw [D.map_one_eq_zero]; exact F.zero_mem⟩
      add_mem' := fun hx hy => ⟨F.add_mem hx.1 hy.1, by
        rw [map_add]
        exact F.add_mem hx.2 hy.2⟩
      mul_mem' := fun hx hy => ⟨F.mul_mem hx.1 hy.1, by
        rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        exact F.add_mem (F.mul_mem hx.1 hy.2) (F.mul_mem hy.1 hx.2)⟩
      inv_mem' := fun _ hx => ⟨F.inv_mem hx.1, by
        rw [D.leibniz_inv, smul_eq_mul]
        exact F.mul_mem (F.neg_mem (F.toSubalgebra.pow_mem (F.inv_mem hx.1) 2)) hx.2⟩
      algebraMap_mem' := fun a => ⟨F.algebraMap_mem a, by rw [hD]; exact F.algebraMap_mem _⟩ }
  have hFG : F ≤ G := IntermediateField.adjoin_le_iff.mpr
    fun y hy => ⟨IntermediateField.subset_adjoin K s hy, hs y hy⟩
  exact (hFG hx).2

section Restriction

variable [IsScalarTower k K L]

/-- The restriction of a derivation to a stable intermediate field. -/
def intermediateFieldDerivation (F : IntermediateField K L)
    (hF : ∀ x ∈ F, D x ∈ F) : Derivation k F F where
  toFun x := ⟨D x, hF x x.property⟩
  map_add' x y := Subtype.ext (map_add D (x : L) (y : L))
  map_smul' c x := Subtype.ext (D.map_smul c (x : L))
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (D.leibniz (x : L) (y : L))

omit hD in
@[simp] theorem intermediateFieldDerivation_coe (F : IntermediateField K L)
    (hF : ∀ x ∈ F, D x ∈ F) (x : F) :
    (intermediateFieldDerivation D F hF x : L) = D (x : L) := rfl

variable [CharZero K]

/-- An algebraic antiderivative of a base element already has an antiderivative in the base. -/
theorem exists_antiderivative_of_isAlgebraic {x : L} {a : K}
    (hx : IsAlgebraic K x) (ha : D x = algebraMap K L a) :
    ∃ y : K, δ y = a := by
  let F := IntermediateField.adjoin K ({x} : Set L)
  letI : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let xF : F := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have hF (y : L) (hy : y ∈ F) : D y ∈ F := by
    apply derivation_mem_intermediateAdjoin δ D hD (s := {x}) _ hy
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    rw [ha]
    exact F.algebraMap_mem a
  let DF := intermediateFieldDerivation D F hF
  have hDF (c : K) : DF (algebraMap K F c) = algebraMap K F (δ c) :=
    Subtype.ext (hD c)
  have hxa : DF xF = algebraMap K F a := Subtype.ext ha
  exact exists_antiderivative_of_finiteExtension δ DF hDF hxa

end Restriction

end

end EValuesFactorization
