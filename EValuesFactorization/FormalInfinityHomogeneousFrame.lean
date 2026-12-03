import EValuesFactorization.FormalInfinityPhaseConstants
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The phase components of a fundamental matrix contain a fundamental frame. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit
open scoped LaurentSeries Polynomial Matrix

variable {k α ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "B" => (LaurentSeries k)[X]
local notation "Λ" => (α →₀ ℤ)
local notation "P" => LaurentLattice α B

local instance (priority := 2500) homogeneousInfinitySelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) homogeneousInfinityGroundModule : Module k B := Algebra.toModule

omit [CharZero k] in
private theorem exists_unitMatrix_columns_of_span {J : Type*} (v : J → ι → k)
    (hSpan : ⊤ ≤ Submodule.span k (Set.range v)) :
    ∃ (pick : ι → J) (M : (Matrix ι ι k)ˣ), ∀ i j, M.val i j = v (pick j) i := by
  let base := Pi.basisFun k ι
  let b := Basis.ofSpan hSpan
  let re := b.indexEquiv base
  let b' := b.reindex re
  have hChoice (j : ι) : ∃ t, v t = b' j :=
    Basis.ofSpan_subset hSpan ⟨re.symm j, (Basis.reindex_apply b re j).symm⟩
  choose pick hpick using hChoice
  let M : (Matrix ι ι k)ˣ :=
    ⟨base.toMatrix b', b'.toMatrix base, base.toMatrix_mul_toMatrix_flip b',
      b'.toMatrix_mul_toMatrix_flip base⟩
  refine ⟨pick, M, fun i j => ?_⟩
  change base.toMatrix b' i j = _
  rw [Basis.toMatrix_apply, ← hpick j]
  exact Pi.basisFun_repr k ι (v (pick j)) i

set_option synthInstance.maxHeartbeats 85000

private def infinityPhaseProjection (Y : Matrix ι ι P) (a : Λ) : Matrix ι ι P :=
  Y.map fun f => AddMonoidAlgebra.single a (f a)

set_option maxHeartbeats 500000 in
private theorem infinityPhaseProjection_horizontal
    (D : Derivation k B B) (w : Λ →+ k) (A : Matrix ι ι B) (Y : Matrix ι ι P)
    (hY : matrixDerivative (phaseDerivation D w) Y =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix A * Y) (a : Λ) :
    matrixDerivative (phaseDerivation D w) (infinityPhaseProjection Y a) =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix A * infinityPhaseProjection Y a := by
  apply Matrix.ext
  intro i j
  change phaseDerivation D w (AddMonoidAlgebra.single a ((Y i j) a)) =
    ∑ l, AddMonoidAlgebra.single 0 (A i l) * AddMonoidAlgebra.single a ((Y l j) a)
  rw [phaseDerivation_single]
  simp only [AddMonoidAlgebra.single_mul_single, zero_add]
  let s : B →+ P := AddMonoidAlgebra.singleAddHom a
  change s (D ((Y i j) a) + w a • (Y i j) a) = ∑ l, s (A i l * (Y l j) a)
  rw [← map_sum s]
  exact congrArg s (congrArg (fun M : Matrix ι ι B => M i j) (phaseMatrixCoefficient_equation D w A Y hY a))

set_option maxHeartbeats 500000 in
private theorem infinityPhaseProjection_sum (Y : Matrix ι ι P)
    (supp : Finset Λ) (hSup : ∀ i j, (Y i j).support ⊆ supp) :
    ∑ a ∈ supp, infinityPhaseProjection Y a = Y := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sum_apply]
  change ∑ a ∈ supp, AddMonoidAlgebra.single a ((Y i j) a) = Y i j
  have hSum : (∑ a ∈ (Y i j).support, AddMonoidAlgebra.single a ((Y i j) a)) =
      ∑ a ∈ supp, AddMonoidAlgebra.single a ((Y i j) a) :=
    Finset.sum_subset (hSup i j) (fun a _ ha => by
      rw [Finsupp.not_mem_support_iff.mp ha, AddMonoidAlgebra.single_zero])
  exact hSum.symm.trans (Finsupp.sum_single _)

set_option maxHeartbeats 1500000 in
/-- One can select a frame from the actual phase coefficients of the
original fundamental matrix. Every selected column has a single phase, and
its Laurent and logarithm coefficients are unchanged. -/
theorem exists_infinityPhaseCoefficientFrame
    {q : ℕ} (hq : 0 < q) (w : Λ →+ k) (hw : Function.Injective w)
    (A : Matrix ι ι B) (Y : (Matrix ι ι P)ˣ)
    (hY : matrixDerivative (phaseDerivation (formalInfinityLaurentLogDerivation q) w) Y.val =
      (AddMonoidAlgebra.singleZeroRingHom : B →+* P).mapMatrix A * Y.val) :
    ∃ (phase : ι → Λ) (column : ι → ι) (V : (Matrix ι ι B)ˣ),
      (∀ i j, V.val i j = (Y.val i (column j)) (phase j)) ∧
      matrixDerivative (formalInfinityLaurentLogDerivation q) V.val +
        V.val * Matrix.diagonal (fun j => algebraMap k B (w (phase j))) = A * V.val := by
  classical
  let D := formalInfinityLaurentLogDerivation (k := k) q
  let δ := phaseDerivation D w
  let e : B →+* P := AddMonoidAlgebra.singleZeroRingHom
  let E := algebraMap k P
  let proj := infinityPhaseProjection Y.val
  have hProj (a : Λ) : matrixDerivative δ (proj a) = e.mapMatrix A * proj a :=
    infinityPhaseProjection_horizontal D w A Y.val hY a
  let T (a : Λ) : Matrix ι ι P := Y.inv * proj a
  have hConst (a : Λ) (i j : ι) : ∃ c : k, T a i j = E c := by
    apply exists_scalar_of_phaseInfinityDerivation_eq_zero hq w hw
    exact congrArg (fun M : Matrix ι ι P => M i j)
      (fundamental_matrix_transition_constant δ (e.mapMatrix A) Y (proj a) hY (hProj a))
  choose c hc using hConst
  let C (a : Λ) : Matrix ι ι k := fun i j => c a i j
  have hC (a : Λ) : E.mapMatrix (C a) = T a := Matrix.ext fun i j => (hc a i j).symm
  have hYC (a : Λ) : Y.val * E.mapMatrix (C a) = proj a := by
    rw [hC, show T a = Y.inv * proj a from rfl, ← mul_assoc,
      show Y.val * Y.inv = 1 from Y.mul_inv, one_mul]
  let supp := (Finset.univ : Finset (ι × ι)).biUnion fun ij => (Y.val ij.1 ij.2).support
  have hProjSum : ∑ a ∈ supp, proj a = Y.val :=
    infinityPhaseProjection_sum Y.val supp fun i j =>
      Finset.subset_biUnion_of_mem (fun ij : ι × ι => (Y.val ij.1 ij.2).support) (Finset.mem_univ (i, j))
  have hCSum : ∑ a ∈ supp, C a = 1 := by
    apply Matrix.map_injective E.injective
    change E.mapMatrix (∑ a ∈ supp, C a) = E.mapMatrix 1
    rw [map_sum, map_one]
    simpa only [hC, T, ← Finset.mul_sum, hProjSum] using (show Y.inv * Y.val = 1 from Y.inv_mul)
  let v (aj : Λ × ι) : ι → k := fun i => C aj.1 i aj.2
  let base := Pi.basisFun k ι
  let W := Submodule.span k (Set.range v)
  have hSpan : ⊤ ≤ W := by
    rw [← base.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hvec : (∑ a ∈ supp, v (a, j)) = base j := by
      funext i
      have h := congrArg (fun M : Matrix ι ι k => M i j) hCSum
      have hOne : (1 : Matrix ι ι k) i j = base j i := by
        by_cases hij : i = j <;> simp [base, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, hij]
      have hSum : (∑ a ∈ supp, v (a, j) i) = (1 : Matrix ι ι k) i j := by
        simpa only [Finset.sum_apply, Matrix.sum_apply, v] using h
      simpa only [Finset.sum_apply] using hSum.trans hOne
    rw [← hvec]
    exact Submodule.sum_mem W fun a _ => Submodule.subset_span (Set.mem_range_self (a, j))
  obtain ⟨pick, M, hM⟩ := exists_unitMatrix_columns_of_span v hSpan
  let S := Y * Units.map E.mapMatrix.toMonoidHom M
  have hMEntry (i j : ι) : M.val i j = C (pick j).1 i (pick j).2 := hM i j
  have hSEntry (i j : ι) : S.val i j = AddMonoidAlgebra.single (pick j).1 ((Y.val i (pick j).2) (pick j).1) := by
    have h := congrArg (fun Z : Matrix ι ι P => Z i (pick j).2) (hYC (pick j).1)
    change (Y.val * E.mapMatrix M.val) i j = _
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, hMEntry]
    exact h
  let one : Multiplicative Λ →* B := 1
  let aug : P →+* B := AddMonoidAlgebra.liftNCRingHom (RingHom.id B) one (fun _ _ => Commute.all _ _)
  have hAug (a : Λ) (x : B) : aug (AddMonoidAlgebra.single a x) = x := by
    change AddMonoidAlgebra.liftNC (RingHom.id B).toAddMonoidHom one (AddMonoidAlgebra.single a x) = x
    rw [AddMonoidAlgebra.liftNC_single]
    exact mul_one x
  let V := Units.map aug.mapMatrix.toMonoidHom S
  have hV (i j : ι) : V.val i j = (Y.val i (pick j).2) (pick j).1 := by
    change aug (S.val i j) = _
    rw [hSEntry, hAug]
  refine ⟨fun j => (pick j).1, fun j => (pick j).2, V, hV, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M : Matrix ι ι B => M i (pick j).2)
    (phaseMatrixCoefficient_equation D w A Y.val hY (pick j).1)
  change D ((Y.val i (pick j).2) (pick j).1) + w (pick j).1 • (Y.val i (pick j).2) (pick j).1 =
    ∑ l, A i l * (Y.val l (pick j).2) (pick j).1 at h
  rw [Algebra.smul_def, mul_comm (algebraMap k B (w (pick j).1))] at h
  rw [Matrix.add_apply, Matrix.mul_diagonal]
  simpa only [matrixDerivative_apply, hV, Matrix.mul_apply] using h

end EValuesFactorization
