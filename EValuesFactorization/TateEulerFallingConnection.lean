import EValuesFactorization.TateDiskDerivative
import EulerFallingConnectionArithmetic

/-! Analytic Euler iterates have exactly the normalized formal falling connection. -/

noncomputable section

open StrictEUnit UniformSpace.Completion
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {s : ℝ≥0} [Fact (0 < s)] {r : ℕ}

/-- The Euler derivation on a closed Tate disk. -/
def euler (f : TateDisk K s) : TateDisk K s :=
  let x : GaussPolynomial K s := Polynomial.X
  (x : TateDisk K s) * derivative f

/-- Analytic Euler differentiation agrees with formal Euler differentiation. -/
theorem taylor_euler [CompleteSpace K] (f : TateDisk K s) :
    taylor s (euler f) = powerSeriesEuler (taylor s f) := by
  rw [euler, map_mul, taylor_derivative, taylor_coe]
  rw [Polynomial.coe_X, powerSeriesEuler]

/-- The falling connection sequence of an analytic Euler matrix is built
inside the same closed disk. -/
def eulerFallingConnection (G : Matrix (Fin r) (Fin r) (TateDisk K s)) :
    ℕ → Matrix (Fin r) (Fin r) (TateDisk K s)
  | 0 => 1
  | n + 1 => fun i j => euler (eulerFallingConnection G n i j) +
      ∑ l, eulerFallingConnection G n i l * G l j -
        (n : TateDisk K s) * eulerFallingConnection G n i j

/-- The Taylor map carries the entire analytic falling connection to the
formal falling connection used in the arithmetic estimates. -/
theorem taylor_eulerFallingConnection [CompleteSpace K]
    (G : Matrix (Fin r) (Fin r) (TateDisk K s)) (n : ℕ) :
    (taylor s).mapMatrix (eulerFallingConnection G n) =
      powerSeriesEulerFallingConnection ((taylor s).mapMatrix G) n := by
  induction n with
  | zero => simp [eulerFallingConnection, powerSeriesEulerFallingConnection]
  | succ n ih =>
    apply Matrix.ext
    intro i j
    have h (u v : Fin r) : taylor s (eulerFallingConnection G n u v) =
        powerSeriesEulerFallingConnection ((taylor s).mapMatrix G) n u v :=
      congrArg (fun M => M u v) ih
    simp only [eulerFallingConnection, powerSeriesEulerFallingConnection,
      RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_add, map_sum, map_mul,
      map_natCast, taylor_euler, h]

end EValuesFactorization.TateDisk
