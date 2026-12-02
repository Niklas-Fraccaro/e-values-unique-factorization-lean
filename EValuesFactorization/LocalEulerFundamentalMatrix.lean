import EValuesFactorization.FrobeniusLocalEuler
import FormalFundamentalMatrixUnit

/-! Normalized formal horizontal matrices for an Euler equation away from zero. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] {d : ℕ}

/-- Convert the local Euler equation to the ordinary derivative equation
using the invertible local coordinate. -/
theorem formalEuler_eq_iff_derivative_eq {t : K} (ht : t ≠ 0)
    (G Y : Matrix (Fin d) (Fin d) K⟦X⟧) :
    (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative Y = G * Y ↔
      formalMatrixDerivative Y = ((PowerSeries.C K t + PowerSeries.X)⁻¹ • G) * Y := by
  let x := PowerSeries.C K t + PowerSeries.X
  have hx : PowerSeries.constantCoeff K x ≠ 0 := by
    change PowerSeries.constantCoeff K (PowerSeries.C K t + PowerSeries.X) ≠ 0
    simpa only [map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero] using ht
  change x • formalMatrixDerivative Y = G * Y ↔ formalMatrixDerivative Y = (x⁻¹ • G) * Y
  rw [Matrix.smul_mul]
  constructor
  · intro h
    rw [← h, smul_smul, PowerSeries.inv_mul_cancel _ hx, one_smul]
  · intro h
    rw [h, smul_smul, mul_comm x, PowerSeries.inv_mul_cancel _ hx, one_smul]

/-- The pinned formal solution with identity constant matrix at a nonzero center. -/
def localEulerFundamentalMatrix (t : K) (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    Matrix (Fin d) (Fin d) K⟦X⟧ :=
  formalFundamentalMatrix ((PowerSeries.C K t + PowerSeries.X)⁻¹ • G)

theorem localEulerFundamentalMatrix_constantCoeff (t : K) (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    (PowerSeries.constantCoeff K).mapMatrix (localEulerFundamentalMatrix t G) = 1 :=
  formalFundamentalMatrix_constantCoeff _

theorem localEulerFundamentalMatrix_isUnit (t : K) (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    IsUnit (localEulerFundamentalMatrix t G) :=
  formalFundamentalMatrix_isUnit _

variable [CharZero K]

theorem localEulerFundamentalMatrix_equation {t : K} (ht : t ≠ 0)
    (G : Matrix (Fin d) (Fin d) K⟦X⟧) :
    (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative (localEulerFundamentalMatrix t G) =
      G * localEulerFundamentalMatrix t G :=
  (formalEuler_eq_iff_derivative_eq ht _ _).mpr (formalFundamentalMatrix_derivative _)

/-- A formal Euler solution is the pinned fundamental matrix times its
initial constant matrix. -/
theorem eq_localEulerFundamentalMatrix_mul_constantCoeff {t : K} (ht : t ≠ 0)
    (G Y : Matrix (Fin d) (Fin d) K⟦X⟧)
    (hY : (PowerSeries.C K t + PowerSeries.X) • formalMatrixDerivative Y = G * Y) :
    Y = localEulerFundamentalMatrix t G * (PowerSeries.C K).mapMatrix ((PowerSeries.constantCoeff K).mapMatrix Y) := by
  let A := (PowerSeries.C K t + PowerSeries.X)⁻¹ • G
  let F := localEulerFundamentalMatrix t G
  obtain ⟨U, hU⟩ := localEulerFundamentalMatrix_isUnit t G
  change (U : Matrix (Fin d) (Fin d) K⟦X⟧) = F at hU
  have hDU : matrixDerivative (PowerSeries.derivative K) (U : Matrix (Fin d) (Fin d) K⟦X⟧) =
      A * (U : Matrix (Fin d) (Fin d) K⟦X⟧) := by
    rw [hU]
    exact formalFundamentalMatrix_derivative A
  have hDY : matrixDerivative (PowerSeries.derivative K) Y = A * Y :=
    (formalEuler_eq_iff_derivative_eq ht _ _).mp hY
  let Z := (↑U⁻¹ : Matrix (Fin d) (Fin d) K⟦X⟧) * Y
  have hD := fundamental_matrix_transition_constant (PowerSeries.derivative K) A U Y hDU hDY
  have hZY : F * Z = Y := by
    rw [← hU]
    change (U : Matrix (Fin d) (Fin d) K⟦X⟧) * ((↑U⁻¹ : Matrix (Fin d) (Fin d) K⟦X⟧) * Y) = Y
    rw [← mul_assoc, U.mul_inv, one_mul]
  have hZ₀ : (PowerSeries.constantCoeff K).mapMatrix Z = (PowerSeries.constantCoeff K).mapMatrix Y := by
    have h := congrArg (PowerSeries.constantCoeff K).mapMatrix hZY
    change (PowerSeries.constantCoeff K).mapMatrix (F * Z) =
      (PowerSeries.constantCoeff K).mapMatrix Y at h
    rw [map_mul, show (PowerSeries.constantCoeff K).mapMatrix F = 1 from
      localEulerFundamentalMatrix_constantCoeff t G, one_mul] at h
    exact h
  have hZ : Z = (PowerSeries.C K).mapMatrix ((PowerSeries.constantCoeff K).mapMatrix Z) := by
    ext i j : 1
    apply PowerSeries.derivative.ext
    · have h := congrArg (fun Q : Matrix (Fin d) (Fin d) K⟦X⟧ => Q i j) hD
      simpa only [Z, matrixDerivative_apply, Matrix.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, PowerSeries.derivative_C] using h
    · simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  calc
    Y = F * Z := hZY.symm
    _ = _ := congrArg (F * ·) (hZ.trans (congrArg (PowerSeries.C K).mapMatrix hZ₀))

end EValuesFactorization
