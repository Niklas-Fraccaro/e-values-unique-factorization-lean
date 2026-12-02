import EValuesFactorization.ChristolGaussGauge
import EValuesFactorization.TateDiskRestriction

/-! A fixed Christol gauge can be restricted to all the smaller concentric disks. -/

noncomputable section

open Polynomial UniformSpace.Completion
open scoped NNReal ENNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s r : ℝ≥0} [Fact (0 < s)] [Fact (0 < r)] {d : ℕ}

@[simp] theorem restrict_algebraMap (hs : s ≤ r) (a : K) :
    restrict hs (algebraMap K (TateDisk K r) a) = algebraMap K (TateDisk K s) a :=
  restrict_coe hs (show GaussPolynomial K r from Polynomial.C a)

@[simp] theorem restrict_euler (hs : s ≤ r) (f : TateDisk K r) :
    restrict hs (euler f) = euler (restrict hs f) := by
  simp only [euler, map_mul, restrict_coe, restrict_derivative]

@[simp] theorem restrict_rotate (hs : s ≤ r) {ζ : K} (hu : ‖ζ‖₊ = 1) (f : TateDisk K r) :
    restrict hs (rotate hu f) = rotate hu (restrict hs f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((continuous_restrict hs).comp (isometry_rotate hu).continuous)
        ((isometry_rotate hu).continuous.comp (continuous_restrict hs))
  | ih P =>
      simp only [rotate_coe, restrict_coe]

/-- All the falling connection matrices restrict to the corresponding
connection matrices of the restricted system. -/
theorem restrict_eulerFallingConnection (hs : s ≤ r) (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (n : ℕ) :
    (restrict hs).mapMatrix (eulerFallingConnection G n) =
      eulerFallingConnection ((restrict hs).mapMatrix G) n := by
  let σ : TateDisk K r →+* TateDisk K s := restrict hs
  induction n with
  | zero => change σ.mapMatrix 1 = 1; exact map_one _
  | succ n ih =>
      let A := eulerFallingConnection G n
      have hStep : eulerFallingConnection G (n + 1) = A.map euler + A * G - (n : TateDisk K r) • A := by
        ext i j : 1
        rfl
      have hE : σ.mapMatrix (A.map euler) = (σ.mapMatrix A).map euler :=
        Matrix.ext fun i j => restrict_euler hs (A i j)
      have hN : σ.mapMatrix ((n : TateDisk K r) • A) = (n : TateDisk K s) • σ.mapMatrix A := by
        ext i j : 1
        change σ ((n : TateDisk K r) * A i j) = (n : TateDisk K s) * σ (A i j)
        rw [map_mul, map_natCast]
      change σ.mapMatrix (eulerFallingConnection G (n + 1)) = _
      rw [hStep, map_sub, map_add, hE, map_mul, hN, ih]
      rfl

variable {p : ℕ} [Fact (0 < r ^ p)] [Fact (0 < s ^ p)]

private theorem expand_coe_restriction (hp : 0 < p) (P : GaussPolynomial K (r ^ p)) :
    expand K r p hp (P : TateDisk K (r ^ p)) =
      (↑(show GaussPolynomial K r from Polynomial.expand K p (P : K[X])) : TateDisk K r) :=
  UniformSpace.Completion.map_coe (polynomialExpand_isometry K r p hp).uniformContinuous P

/-- Restriction commutes with the Tate power substitution. -/
theorem restrict_expand (hp : 0 < p) (hs : s ≤ r) (f : TateDisk K (r ^ p)) :
    restrict hs (expand K r p hp f) =
      expand K s p hp (restrict (pow_le_pow_left' hs p) f) := by
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq ((continuous_restrict hs).comp (expand_isometry K r p hp).continuous)
        ((expand_isometry K s p hp).continuous.comp (continuous_restrict (pow_le_pow_left' hs p)))
  | ih P =>
      simp only [expand_coe_restriction, restrict_coe]

end EValuesFactorization.TateDisk

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {s r : ℝ≥0} [Fact (0 < s)] [Fact (0 < r)] {d : ℕ}

/-- Restriction preserves convergence of the Christol series and sends its
sum to the Christol rotation of the restricted connection. -/
theorem restrict_christolRotationMatrix (hs : s ≤ r) (ζ : K)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (hSum : ∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j) :
    let σ := TateDisk.restrict (K := K) hs
    let G' := σ.mapMatrix G
    (∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G' n i j) ∧
      σ.mapMatrix (christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)) =
        christolRotationMatrix ζ (TateDisk.eulerFallingConnection G') := by
  let σ := TateDisk.restrict (K := K) hs
  let G' := σ.mapMatrix G
  let w (n : ℕ) := (ζ - 1) ^ n / (n.factorial : K)
  let A := TateDisk.eulerFallingConnection G
  let A' := TateDisk.eulerFallingConnection G'
  have hσ : Continuous σ := TateDisk.continuous_restrict hs
  have hEntry (n : ℕ) (i j : Fin d) : σ (w n • A n i j) = w n • A' n i j := by
    have h := congrArg (fun M : Matrix (Fin d) (Fin d) (TateDisk K s) => M i j)
      (TateDisk.restrict_eulerFallingConnection hs G n)
    change σ (A n i j) = A' n i j at h
    rw [Algebra.smul_def, map_mul, TateDisk.restrict_algebraMap, h]
    rw [Algebra.smul_def]
  have hS (i j : Fin d) :
      HasSum (fun n => w n • A' n i j) (σ ((christolRotationMatrix ζ A) i j)) := by
    have h := (hSum i j).hasSum.map σ hσ
    change HasSum (fun n => σ (w n • A n i j)) (σ ((christolRotationMatrix ζ A) i j)) at h
    simp only [hEntry] at h
    exact h
  refine ⟨fun i j => (hS i j).summable, ?_⟩
  exact Matrix.ext fun i j => (hS i j).tsum_eq.symm

section GaussRadius

variable {E : Type*} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  [Algebra K E] [CharZero E]

set_option maxHeartbeats 2200000 in
/-- The same analytic Frobenius descendant gives the power identity at
each smaller radius where the original connection is above the affine threshold. -/
theorem capped_gaussEulerRadius_pow_of_christol_descent_restrict
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] [Fact (0 < r ^ p)] [Fact (0 < s ^ p)]
    {ζ : K} (hζ : IsPrimitiveRoot (algebraMap K E ζ) p) (hu : ‖ζ‖₊ = 1) (ha : ‖algebraMap K E ζ‖₊ = 1)
    {t : E} (ht : IsGaussPoint (K := K) s t) (hs : s ≤ r)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (D : Matrix (Fin d) (Fin d) (TateDisk K (r ^ p)))
    (H : (Matrix (Fin d) (Fin d) (TateDisk K r))ˣ)
    (hSummable : ∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j)
    (hCov : (TateDisk.rotate hu).mapMatrix (H : Matrix (Fin d) (Fin d) (TateDisk K r)) *
      christolRotationMatrix ζ (TateDisk.eulerFallingConnection G) = H)
    (hGauge : (TateDisk.expand K r p (Fact.out : p.Prime).pos).mapMatrix D *
      (H : Matrix (Fin d) (Fin d) (TateDisk K r)) =
        (H : Matrix (Fin d) (Fin d) (TateDisk K r)).map TateDisk.euler +
          (H : Matrix (Fin d) (Fin d) (TateDisk K r)) * G) :
    let τ := (TateDisk.taylor s).comp (TateDisk.translateToGaussPoint ht)
    let τ' := (TateDisk.taylor (s ^ p)).comp
      (TateDisk.translateToGaussPoint (ht.pow (Fact.out : p.Prime).pos))
    let G' := (TateDisk.restrict hs).mapMatrix G
    let D' := (TateDisk.restrict (pow_le_pow_left' hs p)).mapMatrix D
    let Y := localEulerFundamentalMatrix t (τ.mapMatrix G')
    let W := localEulerFundamentalMatrix (t ^ p) ((p : E)⁻¹ • τ'.mapMatrix D')
    (‖(algebraMap K E ζ - 1) * t‖₊ : ℝ≥0∞) < min (s : ℝ≥0∞) (matrixPowerSeriesRadius Y) →
      min ((s : ℝ≥0∞) ^ p) (matrixPowerSeriesRadius W) =
        (min (s : ℝ≥0∞) (matrixPowerSeriesRadius Y)) ^ p := by
  have hp : p.Prime := Fact.out
  let σ := TateDisk.restrict (K := K) hs
  let σ' := TateDisk.restrict (K := K) (pow_le_pow_left' hs p)
  let G' := σ.mapMatrix G
  let D' := σ'.mapMatrix D
  let H' := Units.map σ.mapMatrix.toMonoidHom H
  let P : Matrix (Fin d) (Fin d) (TateDisk K r) := H
  let V : Matrix (Fin d) (Fin d) (TateDisk K s) := H'
  obtain ⟨hSum, hRotation⟩ := restrict_christolRotationMatrix hs ζ G hSummable
  have hCov' : (TateDisk.rotate hu).mapMatrix V *
      christolRotationMatrix ζ (TateDisk.eulerFallingConnection G') = V := by
    have hRot : σ.mapMatrix ((TateDisk.rotate hu).mapMatrix P) = (TateDisk.rotate hu).mapMatrix V := by
      ext i j : 1
      change σ (TateDisk.rotate hu (P i j)) = TateDisk.rotate hu (σ (P i j))
      exact TateDisk.restrict_rotate hs hu (P i j)
    have h := congrArg σ.mapMatrix hCov
    change σ.mapMatrix ((TateDisk.rotate hu).mapMatrix
        (H : Matrix (Fin d) (Fin d) (TateDisk K r)) *
          christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)) = V at h
    rw [map_mul, hRot, hRotation] at h
    exact h
  have hGauge' : (TateDisk.expand K s p hp.pos).mapMatrix D' * V = V.map TateDisk.euler + V * G' := by
    have hE : σ.mapMatrix (P.map TateDisk.euler) = V.map TateDisk.euler := by
      ext i j : 1
      change σ (TateDisk.euler (P i j)) = TateDisk.euler (σ (P i j))
      exact TateDisk.restrict_euler hs (P i j)
    have hP : σ.mapMatrix ((TateDisk.expand K r p hp.pos).mapMatrix D) =
        (TateDisk.expand K s p hp.pos).mapMatrix D' :=
      Matrix.ext fun i j => TateDisk.restrict_expand hp.pos hs (D i j)
    have h := congrArg σ.mapMatrix hGauge
    change σ.mapMatrix ((TateDisk.expand K r p hp.pos).mapMatrix D *
        (H : Matrix (Fin d) (Fin d) (TateDisk K r))) =
      σ.mapMatrix ((H : Matrix (Fin d) (Fin d) (TateDisk K r)).map TateDisk.euler +
        (H : Matrix (Fin d) (Fin d) (TateDisk K r)) * G) at h
    rw [map_mul, hP, map_add, hE, map_mul] at h
    exact h
  exact capped_gaussEulerRadius_pow_of_christol_descent p hζ hu ha ht G' D' H' hSum hCov' hGauge'

end GaussRadius

end EValuesFactorization
