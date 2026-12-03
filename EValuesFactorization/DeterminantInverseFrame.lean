import EValuesFactorization.AnalyticEulerReductionNormalization
import Stage15TwoSidedDeterminantClassification
import Mathlib.Data.Matrix.Block

/-! A generating fundamental matrix with its determinant inverse as one entry. -/

noncomputable section

open StrictEUnit
open scoped Matrix

namespace EValuesFactorization

variable {R S B K : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Add the scalar determinant-inverse solution as the last diagonal block. -/
def determinantInverseFrame (Y : (Matrix ι ι R)ˣ) : (Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) R)ˣ :=
  ⟨Matrix.fromBlocks Y.val 0 0 (Matrix.scalar (Fin 1) Y.inv.det),
    Matrix.fromBlocks Y.inv 0 0 (Matrix.scalar (Fin 1) Y.val.det),
    by rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
       Y.val_inv, ← map_mul, ← Matrix.det_mul, Y.inv_val, Matrix.det_one, map_one, Matrix.fromBlocks_one],
    by rw [Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
       Y.inv_val, ← map_mul, ← Matrix.det_mul, Y.val_inv, Matrix.det_one, map_one, Matrix.fromBlocks_one]⟩

/-- The added scalar row solves the connection with negative trace. -/
def determinantInverseConnection (A : Matrix ι ι R) : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) R :=
  Matrix.fromBlocks A 0 0 (Matrix.scalar (Fin 1) (-A.trace))

theorem determinantInverseConnection_map [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    (determinantInverseConnection A).map f = determinantInverseConnection (A.map f) := by
  have hTrace : f A.trace = (A.map f).trace := by simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;> simp [determinantInverseConnection, Matrix.map_apply, hTrace]
  obtain rfl : i = j := Subsingleton.elim _ _
  simp [hTrace]

theorem determinantInverseConnection_smul (c : R) (A : Matrix ι ι R) :
    determinantInverseConnection (c • A) = c • determinantInverseConnection A := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [determinantInverseConnection, Matrix.smul_apply, Matrix.trace_smul, smul_neg]
  obtain rfl : i = j := Subsingleton.elim _ _
  simp

set_option maxHeartbeats 1300000 in
/-- The original fundamental equation supplies the added determinant-inverse
equation over the same base. -/
theorem determinantInverseFrame_equation [CommRing K] [Algebra K R] (δ : Derivation K R R)
    (A : Matrix ι ι R) (Y : (Matrix ι ι R)ˣ)
    (hY : matrixDerivative δ Y.val = A * Y.val) :
    matrixDerivative δ (determinantInverseFrame Y).val =
      determinantInverseConnection A * (determinantInverseFrame Y).val := by
  have hInv : matrixDerivative δ Y.inv = 0 * Y.inv - Y.inv * A := by
    have h := matrixDerivative_inv_transport δ Y (0 : Matrix ι ι R) A
      (by simpa only [Matrix.mul_zero, add_zero] using hY)
    exact eq_sub_of_add_eq h
  have hDet : δ (Y.inv.det) = -A.trace * Y.inv.det := by
    simpa only [Matrix.trace_zero, zero_sub] using derivation_det_two_sided δ 0 A Y.inv hInv
  have hD : matrixDerivative δ (determinantInverseFrame Y).val =
      Matrix.fromBlocks (matrixDerivative δ Y.val) 0 0 (Matrix.scalar (Fin 1) (δ (Y.inv.det))) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [determinantInverseFrame, matrixDerivative_apply]
    obtain rfl : i = j := Subsingleton.elim _ _
    simp
  rw [hD, hY, hDet]
  unfold determinantInverseConnection
  change Matrix.fromBlocks (A * Y.val) 0 0 (Matrix.scalar (Fin 1) (-A.trace * Y.inv.det)) =
    Matrix.fromBlocks A 0 0 (Matrix.scalar (Fin 1) (-A.trace)) *
      Matrix.fromBlocks Y.val 0 0 (Matrix.scalar (Fin 1) Y.inv.det)
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, map_mul]

/-- The entries of the enlarged matrix generate the original PV algebra. -/
theorem determinantInverseFrame_generates [CommRing B] [Algebra B R] (Y : (Matrix ι ι R)ˣ)
    (hGen : Algebra.adjoin B (insert Y.inv.det (Set.range fun ij : ι × ι => Y.val ij.1 ij.2)) = ⊤) :
    Algebra.adjoin B (Set.range fun ij : (ι ⊕ Fin 1) × (ι ⊕ Fin 1) =>
      (determinantInverseFrame Y).val ij.1 ij.2) = ⊤ := by
  apply top_unique
  rw [← hGen]
  apply Algebra.adjoin_mono
  intro x hx
  rcases hx with rfl | ⟨⟨i, j⟩, rfl⟩
  · exact ⟨(Sum.inr 0, Sum.inr 0), by simp [determinantInverseFrame, Matrix.scalar_apply]⟩
  · exact ⟨(Sum.inl i, Sum.inl j), rfl⟩

/-- Reindex the augmented frame by the corresponding positive finite rank. -/
def determinantInverseFinFrame {n : ℕ} (Y : (Matrix (Fin n) (Fin n) R)ˣ) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ :=
  Units.map (Matrix.reindexAlgEquiv R R finSumFinEquiv).toRingEquiv.toMonoidHom (determinantInverseFrame Y)

def determinantInverseFinConnection {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (determinantInverseConnection A)

theorem determinantInverseFinConnection_map [CommRing S] {n : ℕ} (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    (determinantInverseFinConnection A).map f = determinantInverseFinConnection (A.map f) := by
  have h := determinantInverseConnection_map f A
  exact Matrix.ext fun i j => congrArg (fun M => M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) h

theorem determinantInverseFinConnection_smul {n : ℕ} (c : R) (A : Matrix (Fin n) (Fin n) R) :
    determinantInverseFinConnection (c • A) = c • determinantInverseFinConnection A := by
  have h := determinantInverseConnection_smul c A
  exact Matrix.ext fun i j => congrArg (fun M => M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) h

theorem determinantInverseFinFrame_equation [CommRing K] [Algebra K R] {n : ℕ} (δ : Derivation K R R)
    (A : Matrix (Fin n) (Fin n) R) (Y : (Matrix (Fin n) (Fin n) R)ˣ)
    (hY : matrixDerivative δ Y.val = A * Y.val) :
    matrixDerivative δ (determinantInverseFinFrame Y).val =
      determinantInverseFinConnection A * (determinantInverseFinFrame Y).val := by
  let e := Matrix.reindexAlgEquiv R R (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
  change matrixDerivative δ (e (determinantInverseFrame Y).val) =
    e (determinantInverseConnection A) * e (determinantInverseFrame Y).val
  rw [← map_mul, ← determinantInverseFrame_equation δ A Y hY]
  exact Matrix.ext fun _ _ => rfl

theorem determinantInverseFinFrame_generates [CommRing B] [Algebra B R] {n : ℕ}
    (Y : (Matrix (Fin n) (Fin n) R)ˣ)
    (hGen : Algebra.adjoin B (insert Y.inv.det (Set.range fun ij : Fin n × Fin n => Y.val ij.1 ij.2)) = ⊤) :
    Algebra.adjoin B (Set.range fun ij : Fin (n + 1) × Fin (n + 1) =>
      (determinantInverseFinFrame Y).val ij.1 ij.2) = ⊤ := by
  have hOld := determinantInverseFrame_generates Y hGen
  apply top_unique
  rw [← hOld]
  apply Algebra.adjoin_mono
  rintro x ⟨⟨i, j⟩, rfl⟩
  refine ⟨(finSumFinEquiv i, finSumFinEquiv j), ?_⟩
  change (determinantInverseFrame Y).val (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end EValuesFactorization
