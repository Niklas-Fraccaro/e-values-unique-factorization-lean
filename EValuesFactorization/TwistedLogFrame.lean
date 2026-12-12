import EValuesFactorization.FormalLogFrameUnit
import Stage15TwoSidedDeterminantClassification
import FrobeniusIntegerShiftEquation
import LogSolutionConnectionIntertwining
import Mathlib.Data.Rat.Floor

/-! Laurent Frobenius matrices from formal logarithmic frames. -/

noncomputable section

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

namespace EValuesFactorization

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

local notation "S" => LaurentSeries K
local notation "P" => S[X]
local notation "Δ" => (formalLaurentLogDerivation (k := K) 1)

local instance (priority := 2500) : Module P P := Semiring.toModule
local instance (priority := 2500) : Module K P := Algebra.toModule

omit [CharZero K] in
private theorem formalLogEuler_one (f : P) : Δ f = logPolynomialEuler 1 f := by
  change (algebraMap K P (((1 : ℕ) : K)⁻¹)) * logPolynomialEuler ((1 : ℕ) : K) f = _
  rw [Nat.cast_one, inv_one, map_one, one_mul]

omit [CharZero K] in
private theorem formalLogEuler_eigenvalue_is_integer (a : K) {f : P} (hf : f ≠ 0)
    (h : Δ f = Polynomial.C (HahnSeries.C a : S) * f) : ∃ n : ℤ, (n : K) = a := by
  have hTop : f.coeff f.natDegree ≠ 0 := Polynomial.coeff_natDegree.trans_ne
    (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hNext := Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (Nat.lt_succ_self f.natDegree)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (f.coeff f.natDegree).coeff n ≠ 0 := by
    by_contra! h₀
    apply hTop
    ext n
    simpa only [HahnSeries.coeff_zero] using h₀ n
  have heq := congrArg (fun g : P => (g.coeff f.natDegree).coeff n) h
  simp only [formalLogEuler_one, logPolynomialEuler_coeff, hNext, zero_mul, mul_zero, add_zero,
    Polynomial.coeff_C_mul, laurentEuler_coeff, HahnSeries.C_apply, coeff_single_zero_mul] at heq
  exact ⟨n, mul_right_cancel₀ hn heq⟩

omit [CharZero K] in
private theorem matrix_derivative_diff_right (A C : Matrix I I P)
    (Y : (Matrix I I P)ˣ) (Z : Matrix I I P)
    (hY : matrixDerivative Δ Y.val + Y.val * C = A * Y.val)
    (hZ : matrixDerivative Δ Z + Z * C = A * Z) :
    let H := (Y⁻¹).val * Z
    matrixDerivative Δ H = C * H - H * C := by
  intro H
  have hProd : Y.val * H = Z := Y.mul_inv_cancel_left Z
  have hd := matrixDerivative_mul Δ Y.val H
  rw [hProd, eq_sub_of_add_eq hY, eq_sub_of_add_eq hZ] at hd
  apply Y.isUnit.mul_left_cancel
  calc
    _ = A * Z - Z * C - (A * Y.val - Y.val * C) * H := eq_sub_of_add_eq' hd.symm
    _ = _ := by
      rw [← hProd]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel

omit [CharZero K] in
private theorem formalLog_const_matrix (M : Matrix I I K) :
    ((algebraMap K P).mapMatrix M).map Polynomial.derivative = 0 := by
  ext i j : 1
  change (Polynomial.C (algebraMap K S (M i j))).derivative = 0
  exact Polynomial.derivative_C

omit [CharZero K] in
private theorem formalLog_C_matrix_derivative (A : Matrix I I S) :
    ((Polynomial.C : S →+* P).mapMatrix A).map Polynomial.derivative = 0 := by
  ext i j : 1
  exact Polynomial.derivative_C

omit [CharZero K] [DecidableEq I] in
private theorem formalLog_mul_derivative (A B : Matrix I I P) :
    (A * B).map Polynomial.derivative = A.map Polynomial.derivative * B + A * B.map Polynomial.derivative := by
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib, add_comm, mul_comm, mul_left_comm]

/-- A twisted logarithmic matrix with distinct exponent classes has its log
generator over the constants, block diagonal in the exponent classes. -/
theorem exists_logGenerator_of_twistedFormalFrame (A : Matrix I I S) (a : I → K)
    (hDistinct : ∀ i j, a i ≠ a j → ∀ n : ℤ, a i - a j ≠ (n : K))
    (Y : (Matrix I I P)ˣ)
    (hY : matrixDerivative Δ Y.val + Y.val * (algebraMap K P).mapMatrix (Matrix.diagonal a) =
      (Polynomial.C : S →+* P).mapMatrix A * Y.val) :
    ∃ N : Matrix I I K, Commute N (Matrix.diagonal a) ∧
      Y.val.map Polynomial.derivative = Y.val * (algebraMap K P).mapMatrix N := by
  classical
  let C := (algebraMap K P).mapMatrix (Matrix.diagonal a)
  let B := (Polynomial.C : S →+* P).mapMatrix A
  let Z := Y.val.map Polynomial.derivative
  have hD (M : Matrix I I P) : (matrixDerivative Δ M).map Polynomial.derivative =
      matrixDerivative Δ (M.map Polynomial.derivative) :=
    Matrix.ext fun i j => (formalLaurentLogDerivation_commutes_logDerivative 1 (M i j)).symm
  have hZ : matrixDerivative Δ Z + Z * C = B * Z := by
    have h := congrArg (fun M : Matrix I I P => M.map Polynomial.derivative) hY
    dsimp only at h
    change (matrixDerivative Δ Y.val + Y.val * C).map Polynomial.derivative =
      (B * Y.val).map Polynomial.derivative at h
    rw [Matrix.map_add Polynomial.derivative (fun _ _ => Polynomial.derivative_add), hD, formalLog_mul_derivative,
      formalLog_mul_derivative, formalLog_const_matrix, formalLog_C_matrix_derivative,
      zero_mul, mul_zero, add_zero, zero_add] at h
    exact h
  let H := (Y⁻¹).val * Z
  have hH : matrixDerivative Δ H = C * H - H * C := matrix_derivative_diff_right B C Y Z hY hZ
  have hDiag : C = Matrix.diagonal fun i => algebraMap K P (a i) :=
    Matrix.diagonal_map (map_zero (algebraMap K P))
  have hEntry (i j : I) : Δ (H i j) = Polynomial.C (HahnSeries.C (a i - a j) : S) * H i j := by
    have h := congrArg (fun M : Matrix I I P => M i j) hH
    change Δ (H i j) = (C * H - H * C) i j at h
    rw [h, hDiag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      mul_comm (H i j), ← sub_mul, ← map_sub]
    rw [Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply]
  have hEntries (i j : I) : ∃ x : K, H i j = algebraMap K P x ∧ (a i ≠ a j → x = 0) := by
    by_cases h : a i = a j
    · have hZero : logPolynomialEuler 1 (H i j) = 0 := by
        simpa [formalLogEuler_one, h] using hEntry i j
      obtain ⟨c, hc⟩ := (logPolynomialEuler_eq_zero_iff_exists_scalar (1 : K) one_ne_zero (H i j)).mp hZero
      refine ⟨c, ?_, fun hne => (hne h).elim⟩
      rw [Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
      exact hc
    · have hz : H i j = 0 := by
        by_contra hz
        obtain ⟨n, hn⟩ := formalLogEuler_eigenvalue_is_integer _ hz (hEntry i j)
        exact hDistinct i j h n hn.symm
      exact ⟨0, by simp [hz], fun _ => rfl⟩
  choose entries hVal hSupp using hEntries
  let N := Matrix.of entries
  have hComm : Commute N (Matrix.diagonal a) := by
    ext i j : 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : a i = a j
    · rw [hij, mul_comm]
    · change entries i j * a j = a i * entries i j
      rw [hSupp i j hij, mul_zero, zero_mul]
  have hNH : H = (algebraMap K P).mapMatrix N := Matrix.ext hVal
  refine ⟨N, hComm, ?_⟩
  change Z = Y.val * (algebraMap K P).mapMatrix N
  rw [← hNH]
  exact (Y.mul_inv_cancel_left Z).symm

private theorem isUnit_twistedFormalFrame (A : Matrix I I S) (a : I → K)
    (Y : Matrix I I P) (hDet : Y.det ≠ 0)
    (hY : matrixDerivative Δ Y + Y * (algebraMap K P).mapMatrix (Matrix.diagonal a) =
      (Polynomial.C : S →+* P).mapMatrix A * Y) : IsUnit Y := by
  let C := (algebraMap K S).mapMatrix (Matrix.diagonal a)
  have hC : (algebraMap K P).mapMatrix (Matrix.diagonal a) = (Polynomial.C : S →+* P).mapMatrix C := rfl
  have h := eq_sub_of_add_eq hY
  rw [hC] at h
  have hTrace (Q : Matrix I I S) : ((Polynomial.C : S →+* P).mapMatrix Q).trace =
      Polynomial.C Q.trace := by simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply,
        Matrix.map_apply, map_sum]
  have hD := derivation_det_two_sided Δ ((Polynomial.C : S →+* P).mapMatrix A)
    ((Polynomial.C : S →+* P).mapMatrix C) Y h
  rw [hTrace, hTrace, ← map_sub] at hD
  exact (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_formalLogScalar_of_differential 1 one_ne_zero _ hDet hD)

set_option maxHeartbeats 1300000 in
private theorem isNilpotent_twistedFormalFrame_logGenerator (A : Matrix I I S) (a : I → K)
    (Y : (Matrix I I P)ˣ) (N : Matrix I I K)
    (hC : Commute N (Matrix.diagonal a))
    (hY : matrixDerivative Δ Y.val + Y.val * (algebraMap K P).mapMatrix (Matrix.diagonal a) =
      (Polynomial.C : S →+* P).mapMatrix A * Y.val)
    (hLog : Y.val.map Polynomial.derivative = Y.val * (algebraMap K P).mapMatrix N) : IsNilpotent N := by
  let f := (algebraMap K P).mapMatrix (m := I)
  let C := f (Matrix.diagonal a)
  let J := f N
  let Q := Y.val * C * (Y⁻¹).val
  have hQprod : Q * Y.val = Y.val * C := by
    change (Y.val * C * (Y⁻¹).val) * Y.val = _
    rw [mul_assoc (Y.val * C), Y.inv_mul, mul_one]
  have hLogQ : Q.map Polynomial.derivative = 0 := by
    apply Y.isUnit.mul_right_cancel
    have h := congrArg (fun M : Matrix I I P => M.map Polynomial.derivative) hQprod
    dsimp only at h
    rw [formalLog_mul_derivative Q Y.val, formalLog_mul_derivative Y.val C,
      show C.map Polynomial.derivative = 0 from formalLog_const_matrix (Matrix.diagonal a),
      mul_zero, add_zero, hLog] at h
    change Q.map Polynomial.derivative * Y.val + Q * (Y.val * J) = (Y.val * J) * C at h
    have hJC : Commute J C := hC.map f
    have hEq : Q * (Y.val * J) = (Y.val * J) * C := by
      rw [← mul_assoc, hQprod, mul_assoc Y.val, ← hJC.eq, ← mul_assoc]
    rw [hEq, add_eq_right] at h
    rwa [zero_mul]
  let Q₀ := Q.map Polynomial.constantCoeff
  have hQ : Q = (Polynomial.C : S →+* P).mapMatrix Q₀ := by
    ext i j : 1
    have h := congrArg (fun M : Matrix I I P => M i j) hLogQ
    change (Q i j).derivative = 0 at h
    exact Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have hD : matrixDerivative Δ Y.val = (Polynomial.C : S →+* P).mapMatrix (A - Q₀) * Y.val := by
    have h := eq_sub_of_add_eq hY
    change matrixDerivative Δ Y.val = (Polynomial.C : S →+* P).mapMatrix A * Y.val - Y.val * C at h
    rw [h, map_sub, sub_mul, ← hQ, hQprod]
  obtain ⟨N', hN', hLog'⟩ := exists_nilpotentLogGenerator_of_formalCoverFrame 1 one_ne_zero (A - Q₀) Y hD
  have hNN' : f N = f N' := Y.isUnit.mul_left_cancel (hLog.symm.trans hLog')
  have hEq : N = N' := Matrix.map_injective (algebraMap K P).injective hNN'
  rwa [hEq]

set_option maxHeartbeats 1300000 in
/-- The log-free part of a complete twisted Frobenius frame is a Laurent
unit satisfying the Euler equation with its actual constant residue. -/
theorem exists_laurentEuler_of_twistedFormalFrame (A : Matrix I I S) (a : I → K)
    (hDistinct : ∀ i j, a i ≠ a j → ∀ n : ℤ, a i - a j ≠ (n : K))
    (Y : Matrix I I P) (hDet : Y.det ≠ 0)
    (hY : matrixDerivative Δ Y + Y * (algebraMap K P).mapMatrix (Matrix.diagonal a) =
      (Polynomial.C : S →+* P).mapMatrix A * Y) :
    ∃ (V : (Matrix I I S)ˣ) (N : Matrix I I K), IsNilpotent N ∧ Commute N (Matrix.diagonal a) ∧
      V.val = Y.map (fun p => p.coeff 0) ∧
      V.val.map laurentEuler + V.val * (algebraMap K S).mapMatrix (Matrix.diagonal a + N) = A * V.val := by
  obtain ⟨U, hU⟩ := isUnit_twistedFormalFrame A a Y hDet hY
  have hDU : matrixDerivative Δ U.val + U.val * (algebraMap K P).mapMatrix (Matrix.diagonal a) =
      (Polynomial.C : S →+* P).mapMatrix A * U.val := by simpa only [hU] using hY
  obtain ⟨N, hC, hLog⟩ := exists_logGenerator_of_twistedFormalFrame A a hDistinct U hDU
  have hN := isNilpotent_twistedFormalFrame_logGenerator A a U N hC hDU hLog
  let e : P →+* S := Polynomial.constantCoeff
  let V := Units.map e.mapMatrix.toMonoidHom U
  let coeff (n : ℕ) (Q : Matrix I I P) := Q.map fun p => p.coeff n
  have hBase (M : Matrix I I K) : e.mapMatrix ((algebraMap K P).mapMatrix M) =
      (algebraMap K S).mapMatrix M := Matrix.ext fun i j => Polynomial.coeff_C_zero
  have hB (M : Matrix I I S) : e.mapMatrix ((Polynomial.C : S →+* P).mapMatrix M) = M :=
    Matrix.ext fun i j => Polynomial.coeff_C_zero
  have hOne : coeff 1 U.val = V.val * (algebraMap K S).mapMatrix N := by
    have h := congrArg e.mapMatrix hLog
    rw [map_mul, hBase] at h
    convert h using 1
    ext i j : 1
    simp only [coeff, Matrix.map_apply, RingHom.mapMatrix_apply, e, Polynomial.constantCoeff_apply,
      Polynomial.coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one]
  have hEv : e.mapMatrix (matrixDerivative Δ U.val) = V.val.map laurentEuler + coeff 1 U.val := by
    ext i j : 1
    change (Δ (U.val i j)).coeff 0 = laurentEuler ((U.val i j).coeff 0) + (U.val i j).coeff 1
    simp only [formalLogEuler_one, logPolynomialEuler_coeff, zero_add, Nat.cast_zero, zero_add,
      mul_one, single_zero_one, one_mul]
  refine ⟨V, N, hN, hC, ?_, ?_⟩
  · change coeff 0 U.val = coeff 0 Y
    rw [hU]
  · have h := congrArg e.mapMatrix hDU
    rw [map_add, map_mul, map_mul, hBase, hB, hEv, hOne] at h
    change _ + V.val * (algebraMap K S).mapMatrix (Matrix.diagonal a) = A * V.val at h
    rw [map_add, mul_add]
    simpa only [add_comm, add_left_comm, add_assoc] using h

set_option maxHeartbeats 1300000 in
/-- Shifting integral parts into the log-polynomial columns gives a Laurent
Euler frame for any split rational Frobenius family. -/
theorem exists_laurentEuler_of_rationalFrobeniusFrame (A : Matrix I I S) (a : I → ℚ)
    (Y : Matrix I I P) (hDet : Y.det ≠ 0)
    (hY : ∀ i j, twistedLogPolynomialEuler (a j : K) (Y i j) =
      ((Polynomial.C : S →+* P).mapMatrix A * Y) i j) :
    ∃ (V : (Matrix I I S)ˣ) (N : Matrix I I K), IsNilpotent N ∧
      Commute N (Matrix.diagonal fun i => ((Int.fract (a i) : ℚ) : K)) ∧
      V.val.map laurentEuler + V.val * (algebraMap K S).mapMatrix
        (Matrix.diagonal (fun i => ((Int.fract (a i) : ℚ) : K)) + N) = A * V.val := by
  classical
  let m (i : I) := ⌊a i⌋
  let b (i : I) : K := (Int.fract (a i) : ℚ)
  let C := (Polynomial.C : S →+* P).mapMatrix A
  let W := Matrix.diagonal fun i => Polynomial.C (single (m i) (1 : K))
  let Z := Y * W
  have hZW (i j : I) : Z i j = frobeniusIntegerShift (m j) (Y i j) := by
    change (Y * W) i j = _
    rw [Matrix.mul_diagonal]
    unfold frobeniusIntegerShift
    rw [mul_comm]
  have hDetZ : Z.det ≠ 0 := by
    change (Y * W).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hDet (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (map_ne_zero Polynomial.C).mpr (HahnSeries.single_ne_zero one_ne_zero))
  have hFrac (j : I) : b j + (m j : K) = (a j : K) := by
    dsimp only [b, m]
    exact_mod_cast Int.fract_add_floor (a j)
  have hDistinct (i j : I) (h : b i ≠ b j) (n : ℤ) : b i - b j ≠ (n : K) := by
    intro he
    apply h
    change ((Int.fract (a i) : ℚ) : K) - ((Int.fract (a j) : ℚ) : K) = (n : K) at he
    have hq : Int.fract (a i) - Int.fract (a j) = (n : ℚ) := by exact_mod_cast he
    have heq := Int.fract_eq_fract.mpr ⟨n, hq⟩
    rw [Int.fract_fract, Int.fract_fract] at heq
    change ((Int.fract (a i) : ℚ) : K) = ((Int.fract (a j) : ℚ) : K)
    exact_mod_cast heq
  have hZ (i j : I) : twistedLogPolynomialEuler (b j) (Z i j) = (C * Z) i j := by
    rw [hZW, frobeniusIntegerShift_twistedEuler, hFrac, hY]
    change frobeniusIntegerShift (m j) ((C * Y) i j) = (C * (Y * W)) i j
    rw [← mul_assoc, Matrix.mul_diagonal]
    unfold frobeniusIntegerShift
    rw [mul_comm]
  have hFrame : matrixDerivative Δ Z + Z * (algebraMap K P).mapMatrix (Matrix.diagonal b) = C * Z := by
    ext i j : 1
    rw [Matrix.add_apply, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero (algebraMap K P)),
      Matrix.mul_diagonal]
    change Δ (Z i j) + Z i j * algebraMap K P (b j) = _
    rw [formalLogEuler_one, mul_comm, Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply,
      ← twistedLogPolynomialEuler_ring_formula]
    exact hZ i j
  obtain ⟨V, N, hN, hC, _, hV⟩ := exists_laurentEuler_of_twistedFormalFrame A b hDistinct Z hDetZ hFrame
  exact ⟨V, N, hN, hC, hV⟩

end EValuesFactorization
