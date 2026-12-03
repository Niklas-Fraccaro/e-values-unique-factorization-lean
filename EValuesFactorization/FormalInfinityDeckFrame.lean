import EValuesFactorization.FormalInfinityDeckDiagonalization
import EValuesFactorization.FormalInfinityFrameTransition

/-! The reciprocal fundamental matrix can be put in both phase and deck normal form. -/

noncomputable section

namespace EValuesFactorization

open HahnSeries StrictEUnit
open scoped LaurentSeries Matrix Polynomial

variable {k ι : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [Fintype ι] [DecidableEq ι]

local notation "L" => LaurentSeries k
local notation "B" => (LaurentSeries k)[X]

local instance (priority := 2500) infinityDeckSelfModule : Module B B := Semiring.toModule
local instance (priority := 2500) infinityDeckGroundModule : Module k B := Algebra.toModule

set_option synthInstance.maxHeartbeats 85000

private theorem formalLogRescale_infinityDerivation (ζ : kˣ) (q : ℕ) (hζ : (ζ : k) ^ q = 1)
    (f : B) : formalLogRescale ζ (formalInfinityLaurentLogDerivation q f) =
      formalInfinityLaurentLogDerivation q (formalLogRescale ζ f) := by
  let x : L := single (q : ℤ) 1
  let σ := formalLogRescale ζ
  have hx : σ (Polynomial.C x) = Polynomial.C x := by
    change (Polynomial.C x).map (formalLaurentRescale ζ) = _
    rw [Polynomial.map_C, show formalLaurentRescale ζ x = single (q : ℤ) ((ζ : k) ^ (q : ℤ)) from
      formalLaurentRescale_single ζ q, zpow_natCast, hζ]
  change σ (-Polynomial.C x * formalLaurentLogDerivation q f) =
    -Polynomial.C x * formalLaurentLogDerivation q (σ f)
  rw [map_mul, map_neg, hx, formalLogRescale_differential]

set_option maxHeartbeats 1500000 in
/-- A phase-diagonal frame can be changed by a single constant matrix so
that both the phase and the period-`q` deck action are diagonal. -/
theorem exists_infinityDeckFrame_of_phaseFrame
    {q : ℕ} (hq : 0 < q) (ζ : kˣ) (hζ : IsPrimitiveRoot (ζ : k) q)
    (A : Matrix ι ι L) (phase : ι → k) (Y : (Matrix ι ι B)ˣ)
    (hY : matrixDerivative (formalInfinityLaurentLogDerivation q) Y.val +
      Y.val * Matrix.diagonal (fun j => algebraMap k B (phase j)) =
        (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Y.val) :
    ∃ (P : (Matrix ι ι k)ˣ) (phase' : ι → k) (w : ι → Fin q) (Z : (Matrix ι ι B)ˣ),
      Z.val = Y.val * (algebraMap k B).mapMatrix P.val ∧
      matrixDerivative (formalInfinityLaurentLogDerivation q) Z.val +
        Z.val * Matrix.diagonal (fun j => algebraMap k B (phase' j)) =
          (A.map (TateDisk.formalLaurentExpand k q hq)).map Polynomial.C * Z.val ∧
      Z.val.map (formalLogRescale ζ) =
        Z.val * Matrix.diagonal (fun j => algebraMap k B ((ζ : k) ^ (w j).val)) := by
  let e := TateDisk.formalLaurentExpand k q hq
  let σ := formalLogRescale ζ
  let D := formalInfinityLaurentLogDerivation (k := k) q
  let r := algebraMap k B
  let R : Matrix ι ι k →+* Matrix ι ι B := r.mapMatrix
  let U := (A.map e).map Polynomial.C
  let Δ := Matrix.diagonal phase
  have hσU : σ.mapMatrix U = U := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (e (A i j))).map (formalLaurentRescale ζ) = Polynomial.C (e (A i j))
    rw [Polynomial.map_C]
    apply congrArg Polynomial.C
    apply HahnSeries.ext
    funext n
    rw [formalLaurentRescale_coeff]
    by_cases hn : n ∈ Set.range (fun j : ℤ => (q : ℤ) * j)
    · obtain ⟨j, rfl⟩ := hn
      rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]
    · rw [TateDisk.formalLaurentExpand_coeff_notin_range _ hq _ hn, mul_zero]
  have hσMat (M : Matrix ι ι k) : σ.mapMatrix (R M) = R M :=
    Matrix.ext fun i j => formalLogRescale_algebraMap ζ (M i j)
  have hDiag (v : ι → k) : R (Matrix.diagonal v) = Matrix.diagonal (fun j => r (v j)) :=
    Matrix.diagonal_map (map_zero r)
  have hσD : σ.mapMatrix (matrixDerivative D Y.val) = matrixDerivative D (σ.mapMatrix Y.val) :=
    Matrix.ext fun i j => formalLogRescale_infinityDerivation ζ q hζ.pow_eq_one (Y.val i j)
  change matrixDerivative D Y.val + Y.val * Matrix.diagonal (fun j => r (phase j)) = U * Y.val at hY
  rw [← hDiag] at hY
  have hσY := congrArg σ.mapMatrix hY
  rw [map_add, map_mul, map_mul, hσD, hσMat, hσU] at hσY
  rw [hDiag] at hY hσY
  obtain ⟨G, hSupport, hG⟩ := exists_constantInfinityFrameTransition hq U phase Y
    (σ.mapMatrix Y.val) hY hσY
  have hIter (n : ℕ) : Y.val.map (fun p => σ^[n] p) = Y.val * (R G) ^ n := by
    induction n with
    | zero => simp
    | succ n hn =>
        have hStep : Y.val.map (fun p => σ^[n + 1] p) =
            σ.mapMatrix (Y.val.map (fun p => σ^[n] p)) :=
          Matrix.ext fun i j => Function.iterate_succ_apply' _ _ _
        rw [hStep, hn, map_mul, map_pow, hσMat, hG, mul_assoc, pow_succ']
  have hPeriodic : R G ^ q = 1 := by
    apply Y.isUnit.mul_left_cancel
    rw [← hIter, mul_one]
    exact Matrix.ext fun i j => formalLogRescale_iterate_of_pow_eq_one ζ q hζ.pow_eq_one (Y.val i j)
  have hPow : G ^ q = 1 := by
    apply Matrix.map_injective r.injective
    change R (G ^ q) = R 1
    rwa [map_pow, map_one]
  have hComm : Commute G Δ := by
    apply Matrix.ext
    intro i j
    change (G * Matrix.diagonal phase) i j = (Matrix.diagonal phase * G) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : G i j = 0
    · rw [h, zero_mul, mul_zero]
    · rw [hSupport i j h, mul_comm]
  obtain ⟨P, phase', w, hP, hPphase⟩ := exists_infinityPhaseDeckDiagonalization hq ζ hζ G hPow phase hComm
  let Z := Y * Units.map R.toMonoidHom P
  have hZ : Z.val = Y.val * R P.val := rfl
  refine ⟨P, phase', w, Z, hZ, ?_, ?_⟩
  · have hDP : matrixDerivative D (R P.val) = 0 :=
      Matrix.ext fun i j => D.map_algebraMap (P.val i j)
    have hPhase : R Δ * R P.val = R P.val * R (Matrix.diagonal phase') := by
      rw [← map_mul R, ← map_mul R, hPphase]
    have hY' : matrixDerivative D Y.val + Y.val * R Δ = U * Y.val := by
      rw [show Δ = Matrix.diagonal phase from rfl, hDiag]
      exact hY
    have h := congrArg (· * R P.val) hY'
    change (matrixDerivative D Y.val + Y.val * R Δ) * R P.val = (U * Y.val) * R P.val at h
    rw [add_mul, mul_assoc Y.val, hPhase, ← mul_assoc Y.val, mul_assoc U] at h
    rw [← hDiag phase', hZ, matrixDerivative_mul, hDP, mul_zero, add_zero]
    exact h
  · rw [← hDiag (fun j => (ζ : k) ^ (w j).val), hZ]
    change σ.mapMatrix (Y.val * R P.val) =
      (Y.val * R P.val) * R (Matrix.diagonal (fun j => (ζ : k) ^ (w j).val))
    rw [map_mul, hσMat, hG, mul_assoc, ← map_mul, hP, map_mul, ← mul_assoc]

end EValuesFactorization
