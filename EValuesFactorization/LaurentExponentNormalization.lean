import EValuesFactorization.LaurentFrobeniusTransition
import EValuesFactorization.LaurentCoefficientMap
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! Moving integral differences of rational exponents into Laurent prefactors. -/

noncomputable section

open HahnSeries LaurentPolynomial StrictEUnit
open scoped LaurentSeries

namespace EValuesFactorization

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

local notation "S" => LaurentSeries K
local notation "C₀" => (HahnSeries.C : K →+* S)
local notation "ψ" => RingHom.mapMatrix (m := I)
  (AlgHom.toRingHom (laurentPolynomialToSeries (k := K)))

omit [CharZero K] in
/-- The diagonal Laurent change of basis with entries `z^(m i)`. -/
def laurentExponentShift (m : I → ℤ) : (Matrix I I (LaurentPolynomial K))ˣ where
  val := Matrix.diagonal fun i => T (m i)
  inv := Matrix.diagonal fun i => T (-m i)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.ext fun i j => by
      by_cases h : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← T_add, add_neg_cancel, T_zero]
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact Matrix.ext fun i j => by
      by_cases h : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← T_add, neg_add_cancel, T_zero]
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

omit [CharZero K] in
theorem laurentExponentShift_series (m : I → ℤ) :
    ψ (laurentExponentShift (K := K) m).val = Matrix.diagonal fun i => single (m i) (1 : K) := by
  change ψ (Matrix.diagonal fun i => (T (m i) : LaurentPolynomial K)) = _
  rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  apply congrArg Matrix.diagonal
  funext i
  exact laurentPolynomialToSeries_single (k := K) (m i) 1

omit [CharZero K] in
theorem laurentExponentShift_inv (m : I → ℤ) :
    (laurentExponentShift (K := K) m)⁻¹ = laurentExponentShift (fun i => -m i) := Units.ext rfl

omit [CharZero K] in
theorem laurentExponentShift_mapped_series {L : Type*} [Field L] (f : K →+* L) (m : I → ℤ) :
    (laurentSeriesMap f).mapMatrix (ψ (laurentExponentShift (K := K) m).val) =
      Matrix.diagonal fun i => single (m i) (1 : L) := by
  rw [laurentExponentShift_series, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
  apply congrArg Matrix.diagonal
  funext i
  rw [laurentSeriesMap_single, map_one]

omit [CharZero K] in
private theorem euler_laurentExponentShift (m : I → ℤ) :
    (ψ (laurentExponentShift (K := K) m).val).map laurentEuler =
      (C₀).mapMatrix (Matrix.diagonal fun i => (m i : K)) * ψ (laurentExponentShift (K := K) m).val := by
  rw [laurentExponentShift_series, RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _),
    Matrix.diagonal_mul_diagonal]
  have hEuler₀ : laurentEuler (0 : S) = 0 := (laurentEulerLinear (k := K)).map_zero
  rw [Matrix.diagonal_map hEuler₀]
  apply congrArg Matrix.diagonal
  funext i
  ext n
  rw [laurentEuler_coeff, HahnSeries.C_apply, coeff_single_zero_mul]
  by_cases h : n = m i
  · subst n
    rfl
  · rw [coeff_single_of_ne h, mul_zero, mul_zero]

omit [CharZero K] [DecidableEq I] in
private theorem euler_mul_matrix (U V : Matrix I I S) :
    (U * V).map laurentEuler = U.map laurentEuler * V + U * V.map laurentEuler := by
  ext i j : 1
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  change laurentEulerLinear (k := K) (∑ l, U i l * V l j) = _
  simp only [map_sum, laurentEulerLinear_apply, laurentEuler_mul, Finset.sum_add_distrib]

/-- Moving the integral parts of the exponents into the Laurent prefactor
preserves its Euler equation with the new constant residue. -/
theorem laurentEuler_shift_to_fractional_exponents
    (A Y : Matrix I I S) (a : I → ℚ) (N : Matrix I I K)
    (hComm : Commute N (Matrix.diagonal fun i => (a i : K)))
    (hY : Y.map laurentEuler + Y * (C₀).mapMatrix (Matrix.diagonal (fun i => (a i : K)) + N) = A * Y) :
    let D := ψ (laurentExponentShift (K := K) fun i => ⌊a i⌋).val
    (Y * D).map laurentEuler + (Y * D) * (C₀).mapMatrix
      (Matrix.diagonal (fun i => ((Int.fract (a i) : ℚ) : K)) + N) = A * (Y * D) := by
  intro D
  let m (i : I) := ⌊a i⌋
  let M := Matrix.diagonal fun i => (m i : K)
  let B := Matrix.diagonal fun i => ((Int.fract (a i) : ℚ) : K)
  let L := Matrix.diagonal fun i => (a i : K)
  have hL : M + B = L := by
    dsimp only [M, B, L]
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      exact_mod_cast Int.floor_add_fract (a i)
    · simp [Matrix.diagonal_apply_ne _ h]
  have hD : D = Matrix.diagonal fun i => single (m i) (1 : K) := laurentExponentShift_series m
  have hDN : Commute D ((C₀).mapMatrix N) := by
    rw [hD]
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : N i j = 0
    · simp [h]
    · have hEq := congrArg (fun Q : Matrix I I K => Q i j) hComm.eq
      change (N * L) i j = (L * N) i j at hEq
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (N i j)] at hEq
      have ha : a j = a i := by exact_mod_cast mul_left_cancel₀ h hEq
      rw [show m j = m i from congrArg Int.floor ha, mul_comm]
  have hDB : Commute D ((C₀).mapMatrix B) := by
    rw [hD, show (C₀).mapMatrix B = Matrix.diagonal (fun i => C₀ ((Int.fract (a i) : ℚ) : K)) by
      rw [RingHom.mapMatrix_apply, show B = Matrix.diagonal _ from rfl, Matrix.diagonal_map (map_zero _)]]
    simp only [Commute, SemiconjBy, Matrix.diagonal_mul_diagonal, mul_comm]
  have hDeriv : D.map laurentEuler = (C₀).mapMatrix M * D := euler_laurentExponentShift m
  change (Y * D).map laurentEuler + (Y * D) * (C₀).mapMatrix (B + N) = A * (Y * D)
  calc
    _ = Y.map laurentEuler * D + Y * ((C₀).mapMatrix M * D) +
        Y * (D * (C₀).mapMatrix B) + Y * (D * (C₀).mapMatrix N) := by
      rw [euler_mul_matrix, hDeriv, map_add]
      noncomm_ring
    _ = (Y.map laurentEuler + Y * (C₀).mapMatrix (L + N)) * D := by
      rw [hDB.eq, hDN.eq, ← hL, map_add, map_add]
      noncomm_ring
    _ = A * (Y * D) := by rw [hY, mul_assoc]

end EValuesFactorization
