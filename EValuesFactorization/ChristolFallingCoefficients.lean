import EulerFallingConnectionArithmetic
import Mathlib.Tactic.NoncommRing

/-! Christol's coefficient identity for a formal regular-singular reduction. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries

namespace EValuesFactorization

variable {K : Type*} [Field K] {r : ℕ}

private def powerSeriesEulerAddHom : K⟦X⟧ →+ K⟦X⟧ where
  toFun := powerSeriesEuler
  map_zero' := by simp [powerSeriesEuler]
  map_add' f g := by simp [powerSeriesEuler, mul_add]

private theorem euler_mul (f g : K⟦X⟧) :
    powerSeriesEuler (f * g) = powerSeriesEuler f * g + f * powerSeriesEuler g := by
  change PowerSeries.X * PowerSeries.derivative K (f * g) =
    (PowerSeries.X * PowerSeries.derivative K f) * g + f * (PowerSeries.X * PowerSeries.derivative K g)
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

/-- Entrywise Euler differentiation obeys the matrix product rule. -/
theorem powerSeriesEuler_matrix_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι K⟦X⟧) :
    (A * B).map powerSeriesEuler = A.map powerSeriesEuler * B + A * B.map powerSeriesEuler := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply]
  change powerSeriesEulerAddHom (∑ l, A i l * B l j) = _
  rw [map_sum]
  change (∑ l, powerSeriesEuler (A i l * B l j)) = _
  simp only [euler_mul, Finset.sum_add_distrib]

/-- The Euler derivation multiplies each coefficient by its degree. -/
theorem coeff_powerSeriesEuler (n : ℕ) (f : K⟦X⟧) :
    PowerSeries.coeff K n (powerSeriesEuler f) = (n : K) * PowerSeries.coeff K n f := by
  change PowerSeries.coeff K n (PowerSeries.X * PowerSeries.derivative K f) = _
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

/-- The falling product of the shifted residue at formal coefficient index `m`. -/
def shiftedResidueFallingProduct (C : Matrix (Fin r) (Fin r) K) (m : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) K
  | 0 => 1
  | n + 1 => shiftedResidueFallingProduct C m n * (C + ((m : K) - (n : K)) • 1)

private theorem falling_matrix_mul_step (G Y : Matrix (Fin r) (Fin r) K⟦X⟧)
    (C : Matrix (Fin r) (Fin r) K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix C) (n : ℕ) :
    powerSeriesEulerFallingConnection G (n + 1) * Y =
      (powerSeriesEulerFallingConnection G n * Y).map powerSeriesEuler +
        (powerSeriesEulerFallingConnection G n * Y) * (PowerSeries.C K).mapMatrix C -
      (n : K⟦X⟧) • (powerSeriesEulerFallingConnection G n * Y) := by
  let F := powerSeriesEulerFallingConnection G n
  have hF : powerSeriesEulerFallingConnection G (n + 1) =
      F.map powerSeriesEuler + F * G - (n : K⟦X⟧) • F := by
    apply Matrix.ext
    intro i j
    rfl
  rw [hF]
  change (F.map powerSeriesEuler + F * G - (n : K⟦X⟧) • F) * Y =
    (F * Y).map powerSeriesEuler + (F * Y) * (PowerSeries.C K).mapMatrix C -
      (n : K⟦X⟧) • (F * Y)
  rw [sub_mul, add_mul, smul_mul_assoc, powerSeriesEuler_matrix_mul, hY]
  noncomm_ring

private theorem coeff_matrix_add (n : ℕ) (A B : Matrix (Fin r) (Fin r) K⟦X⟧) :
    (A + B).map (PowerSeries.coeff K n) = A.map (PowerSeries.coeff K n) + B.map (PowerSeries.coeff K n) :=
  Matrix.map_add _ (fun a b => map_add (PowerSeries.coeff K n) a b) A B

private theorem coeff_matrix_sub (n : ℕ) (A B : Matrix (Fin r) (Fin r) K⟦X⟧) :
    (A - B).map (PowerSeries.coeff K n) = A.map (PowerSeries.coeff K n) - B.map (PowerSeries.coeff K n) :=
  Matrix.map_sub _ (fun a b => map_sub (PowerSeries.coeff K n) a b) A B

private theorem coeff_matrix_mul_const (n : ℕ) (A : Matrix (Fin r) (Fin r) K⟦X⟧)
    (C : Matrix (Fin r) (Fin r) K) :
    (A * (PowerSeries.C K).mapMatrix C).map (PowerSeries.coeff K n) =
      A.map (PowerSeries.coeff K n) * C := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum, PowerSeries.coeff_mul_C]

private theorem coeff_matrix_const_smul (m : ℕ) (a : K) (A : Matrix (Fin r) (Fin r) K⟦X⟧) :
    ((PowerSeries.C K a) • A).map (PowerSeries.coeff K m) = a • A.map (PowerSeries.coeff K m) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul]

/-- Christol's identity (0), evaluated at coefficient `m`. This uses the same
Euler falling sequence as the ordinary divided connection. -/
theorem coeff_eulerFallingConnection_mul_reduction
    (G Y : Matrix (Fin r) (Fin r) K⟦X⟧) (C : Matrix (Fin r) (Fin r) K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix C)
    (m n : ℕ) :
    (powerSeriesEulerFallingConnection G n * Y).map (PowerSeries.coeff K m) =
      Y.map (PowerSeries.coeff K m) * shiftedResidueFallingProduct C m n := by
  induction n with
  | zero => simp [powerSeriesEulerFallingConnection, shiftedResidueFallingProduct]
  | succ n ih =>
      let Z := powerSeriesEulerFallingConnection G n * Y
      have hEuler : (Z.map powerSeriesEuler).map (PowerSeries.coeff K m) =
          (m : K) • Z.map (PowerSeries.coeff K m) := by
        apply Matrix.ext
        intro i j
        exact coeff_powerSeriesEuler m (Z i j)
      rw [falling_matrix_mul_step G Y C hY, coeff_matrix_sub, coeff_matrix_add,
        coeff_matrix_mul_const, ← map_natCast (PowerSeries.C K), coeff_matrix_const_smul, hEuler]
      change (m : K) • Z.map (PowerSeries.coeff K m) + Z.map (PowerSeries.coeff K m) * C -
        (n : K) • Z.map (PowerSeries.coeff K m) =
        Y.map (PowerSeries.coeff K m) *
          (shiftedResidueFallingProduct C m n * (C + ((m : K) - (n : K)) • 1))
      rw [← mul_assoc, ← ih, mul_add, Matrix.mul_smul, Matrix.mul_one, sub_smul]
      abel

/-- The factorial-normalized form is the coefficient identity used in the
finite sums of the weak Frobenius construction. -/
theorem coeff_eulerDividedConnection_mul_reduction
    (G Y : Matrix (Fin r) (Fin r) K⟦X⟧) (C : Matrix (Fin r) (Fin r) K)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix C)
    (m n : ℕ) :
    (powerSeriesEulerDividedConnection G n * Y).map (PowerSeries.coeff K m) =
      ((n.factorial : K)⁻¹) • (Y.map (PowerSeries.coeff K m) * shiftedResidueFallingProduct C m n) := by
  have h : powerSeriesEulerDividedConnection G n =
      PowerSeries.C K ((n.factorial : K)⁻¹) • powerSeriesEulerFallingConnection G n :=
    Matrix.ext fun _ _ => rfl
  rw [h, smul_mul_assoc, coeff_matrix_const_smul, coeff_eulerFallingConnection_mul_reduction G Y C hY]

end EValuesFactorization
