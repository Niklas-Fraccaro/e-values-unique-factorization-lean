import EValuesFactorization.FormalCoverLogZeroEquation
import EValuesFactorization.FormalInfinityFrameTransition

/-! The selected infinity frame keeps its phase equation after removing logarithms. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

set_option synthInstance.maxHeartbeats 85000

omit [CharZero k] in
private theorem formalInfinityLaurentLogDerivation_commutes_logDerivative (q : ℕ) (f : B) :
    formalInfinityLaurentLogDerivation q f.derivative =
      (formalInfinityLaurentLogDerivation q f).derivative := by
  let x : L := single (q : ℤ) 1
  change -Polynomial.C x * formalLaurentLogDerivation q f.derivative =
    (-Polynomial.C x * formalLaurentLogDerivation q f).derivative
  rw [← map_neg Polynomial.C, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, formalLaurentLogDerivation_commutes_logDerivative]

private theorem formalInfinityLaurentLogDerivation_logZero {q : ℕ} (hq : 0 < q) (f : B) :
    (formalInfinityLaurentLogDerivation q f).coeff 0 =
      -(single (q : ℤ) (1 : k)) *
        (algebraMap k L ((q : k)⁻¹) * laurentEuler (f.coeff 0) + f.coeff 1) := by
  let x : L := single (q : ℤ) 1
  change (-Polynomial.C x * formalLaurentLogDerivation q f).coeff 0 = _
  rw [← map_neg Polynomial.C, Polynomial.coeff_C_mul, formalLaurentLogDerivation_constantCoeff q hq.ne']
  simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, add_zero, mul_one, x]

set_option maxHeartbeats 1300000 in
/-- Evaluation at log zero gives an invertible Laurent frame with a
constant log residue and the original exponential phases. -/
theorem exists_infinityLogZeroFrame
    {q : ℕ} (hq : 0 < q) (A : Matrix ι ι L) (phase : ι → k)
    (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y.val +
      Y.val * Matrix.diagonal (fun j => algebraMap k B (phase j)) = A.map Polynomial.C * Y.val) :
    ∃ (F : (Matrix ι ι L)ˣ) (N : Matrix ι ι k),
      (∀ i j, F.val i j = (Y.val i j).coeff 0) ∧
      (∀ i j, N i j ≠ 0 → phase i = phase j) ∧
      A * F.val = -(single (q : ℤ) (1 : k)) •
        (algebraMap k L ((q : k)⁻¹) • F.val.map laurentEuler + F.val * (algebraMap k L).mapMatrix N) +
        F.val * Matrix.diagonal (fun j => algebraMap k L (phase j)) := by
  let D := formalInfinityLaurentLogDerivation (k := k) q
  let e := Polynomial.constantCoeff (R := L)
  let r := algebraMap k L
  let Λ := Matrix.diagonal (fun j => algebraMap k B (phase j))
  let Z := Y.val.map Polynomial.derivative
  have hZ : matrixDerivative D Z + Z * Λ = A.map Polynomial.C * Z := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun M : Matrix ι ι B => (M i j).derivative) hY
    change (D (Y.val i j) + (Y.val * Λ) i j).derivative = ((A.map Polynomial.C * Y.val) i j).derivative at h
    rw [Polynomial.derivative_add, ← formalInfinityLaurentLogDerivation_commutes_logDerivative,
      Matrix.mul_diagonal, Polynomial.derivative_mul, formalLaurentLog_algebraMap, Polynomial.derivative_C,
      mul_zero, add_zero] at h
    rw [Matrix.add_apply, Matrix.mul_diagonal]
    simpa only [matrixDerivative_apply, D, Z, Λ, Matrix.map_apply, Matrix.mul_apply, map_sum,
      formalLaurentLog_algebraMap, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add] using h
  obtain ⟨N, hN, hFactor⟩ :=
    exists_constantInfinityFrameTransition hq (A.map Polynomial.C) phase Y Z hY hZ
  let F := Units.map e.mapMatrix.toMonoidHom Y
  have hF (i j : ι) : F.val i j = (Y.val i j).coeff 0 := rfl
  refine ⟨F, N, hF, hN, ?_⟩
  have hconst (x : k) : e (algebraMap k B x) = r x := by
    rw [formalLaurentLog_algebraMap, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero,
      LaurentSeries.algebraMap_apply, C_apply]
  have hNR : e.mapMatrix ((algebraMap k B).mapMatrix N) = r.mapMatrix N :=
    Matrix.ext fun i j => hconst (N i j)
  have hZ₀ : (Y.val.map (fun p => p.coeff 1)) = F.val * r.mapMatrix N := by
    have h := congrArg e.mapMatrix hFactor
    rw [map_mul, hNR] at h
    change e.mapMatrix Z = F.val * r.mapMatrix N at h
    rw [← h]
    apply Matrix.ext
    intro i j
    change (Y.val i j).coeff 1 = ((Y.val i j).derivative).coeff 0
    simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, add_zero, mul_one]
  have hD₀ : e.mapMatrix (matrixDerivative D Y.val) =
      -(single (q : ℤ) (1 : k)) • (r ((q : k)⁻¹) • F.val.map laurentEuler + F.val * r.mapMatrix N) := by
    rw [← hZ₀]
    exact Matrix.ext fun i j => formalInfinityLaurentLogDerivation_logZero hq (Y.val i j)
  have hΛ : e.mapMatrix Λ = Matrix.diagonal (fun j => r (phase j)) := by
    change (Matrix.diagonal _).map e = _
    rw [Matrix.diagonal_map (map_zero e)]
    exact congrArg Matrix.diagonal (funext fun j => hconst (phase j))
  have hA : e.mapMatrix (A.map Polynomial.C) = A :=
    Matrix.ext fun i j => Polynomial.coeff_C_zero
  have h := congrArg e.mapMatrix hY
  change e.mapMatrix (matrixDerivative D Y.val + Y.val * Λ) =
    e.mapMatrix (A.map Polynomial.C * Y.val) at h
  rw [map_add, map_mul, map_mul, hD₀, hΛ, hA] at h
  exact h.symm

end EValuesFactorization
