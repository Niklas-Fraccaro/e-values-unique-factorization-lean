import EValuesFactorization.ChristolRotation
import EValuesFactorization.FrobeniusGaussTranslation
import EValuesFactorization.LocalEulerFallingConnection
import EValuesFactorization.TateAffineTaylor

/-! Analytic Christol transport acts on horizontal solutions on local Gauss disks. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E] [CharZero E]
  {s r : ℝ≥0} [Fact (0 < s)] [Fact (0 < r)] {d : ℕ}

set_option maxHeartbeats 1500000 in
/-- On every local disk of convergence containing the adjacent affine center,
the original Christol matrix acts by affine rotation on a horizontal solution. -/
theorem christolRotationMatrix_mul_localSolution {t : E} (ht : IsGaussPoint (K := K) r t)
    (hs : s ≤ r) (ζ : K) (hζ : ‖algebraMap K E ζ‖₊ = 1)
    (hc : ‖(algebraMap K E ζ - 1) * t‖₊ < s)
    (G : Matrix (Fin d) (Fin d) (TateDisk K r))
    (V : Matrix (Fin d) (Fin d) (TateDisk E s))
    (hSummable : ∀ i j, Summable fun n =>
      ((ζ - 1) ^ n / (n.factorial : K)) • TateDisk.eulerFallingConnection G n i j)
    (hV : let σ := (TateDisk.restrict (K := E) hs).comp (TateDisk.translateToGaussPoint ht)
      TateDisk.ofPolynomial (r := s) (X + C t) • V.map TateDisk.derivative = σ.mapMatrix G * V) :
    let σ := (TateDisk.restrict (K := E) hs).comp (TateDisk.translateToGaussPoint ht)
    σ.mapMatrix (christolRotationMatrix ζ (TateDisk.eulerFallingConnection G)) * V =
      (TateDisk.affineRootRotation hζ hc.le).mapMatrix V := by
  let σ := (TateDisk.restrict (K := E) hs).comp (TateDisk.translateToGaussPoint ht)
  let a := algebraMap K E ζ
  let w (n : ℕ) := (ζ - 1) ^ n / (n.factorial : K)
  let W (n : ℕ) := algebraMap E (TateDisk E s) ((a - 1) ^ n / (n.factorial : E))
  let A := TateDisk.eulerFallingConnection G
  let B := christolRotationMatrix ζ A
  let x : TateDisk E s := TateDisk.ofPolynomial (X + C t)
  let δ : TateDisk E s := TateDisk.affineRootDisplacement a t
  change σ.mapMatrix B * V = _
  have hσ : Continuous σ := (TateDisk.continuous_restrict hs).comp
    (TateDisk.isometry_translateToGaussPoint ht).continuous
  have hσw (n : ℕ) (g : TateDisk K r) : σ (w n • g) = W n * σ g := by
    rw [Algebra.smul_def, map_mul]
    change TateDisk.restrict hs (TateDisk.translateToGaussPoint ht
      (algebraMap K (TateDisk K r) (w n))) * σ g = _
    rw [TateDisk.restrict_translateToGaussPoint_algebraMap ht hs]
    simp only [W, w, a, map_div₀, map_pow, map_sub, map_one, map_natCast]
  have hSeries (i j k : Fin d) : HasSum
      (fun n => W n * σ (A n i k) * V k j) (σ (B i k) * V k j) := by
    have h := (hSummable i k).hasSum.map σ hσ
    change HasSum (fun n => σ (w n • A n i k)) (σ (B i k)) at h
    simpa only [hσw] using h.mul_right (V k j)
  have hδ : δ = algebraMap E (TateDisk E s) (a - 1) * x := by
    change TateDisk.ofPolynomial (Polynomial.C (a - 1) * (X + C t)) = _
    rw [map_mul]
    rfl
  have hScale (n : ℕ) (f : TateDisk E s) :
      W n * (x ^ n * (TateDisk.derivative^[n]) f) = δ ^ n * TateDisk.hasseDerivative n f := by
    rw [← TateDisk.factorial_smul_hasseDerivative, Algebra.smul_def, hδ, mul_pow,
      ← map_pow (algebraMap E (TateDisk E s)) (a - 1) n]
    have hFac : (n.factorial : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h := map_mul (algebraMap E (TateDisk E s)) ((a - 1) ^ n / (n.factorial : E)) (n.factorial : E)
    rw [div_mul_cancel₀ _ hFac] at h
    change algebraMap E (TateDisk E s) ((a - 1) ^ n) =
      W n * algebraMap E (TateDisk E s) (n.factorial : E) at h
    change W n * (x ^ n * (algebraMap E (TateDisk E s) (n.factorial : E) *
      TateDisk.hasseDerivative n f)) = _
    rw [show W n * (x ^ n * (algebraMap E (TateDisk E s) (n.factorial : E) *
        TateDisk.hasseDerivative n f)) =
      (W n * algebraMap E (TateDisk E s) (n.factorial : E)) *
        (x ^ n * TateDisk.hasseDerivative n f) by ring, ← h, mul_assoc]
  apply Matrix.ext
  intro i j
  have hTotal := hasSum_sum (s := (Finset.univ : Finset (Fin d))) (fun k _ => hSeries i j k)
  have hTerm (n : ℕ) : (∑ k, W n * σ (A n i k) * V k j) =
      δ ^ n * TateDisk.hasseDerivative n (V i j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    change W n * ((σ.mapMatrix (A n) * V) i j) = _
    rw [TateDisk.restrict_translateToGaussPoint_eulerFallingConnection ht hs,
      TateDisk.localEulerFallingConnection_mul t _ V hV]
    exact hScale n (V i j)
  have hResult : HasSum (fun n => δ ^ n * TateDisk.hasseDerivative n (V i j)) ((σ.mapMatrix B * V) i j) := by
    simp only [← hTerm, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact hTotal
  change (σ.mapMatrix B * V) i j = TateDisk.affineRootRotation hζ hc.le (V i j)
  rw [TateDisk.affineRootRotation_eq_tsum_hasseDerivative hζ (hs.trans_eq ht.nnnorm_eq.symm) hc]
  exact hResult.tsum_eq.symm

end EValuesFactorization

namespace EValuesFactorization.TateDisk

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [Algebra K E]
  {s r : ℝ≥0} [Fact (0 < s)] [Fact (0 < r)]

/-- Translating the rotation of the original coordinate gives the affine
rotation of the centered coordinate on each disk preserved by it. -/
theorem restrict_translateToGaussPoint_rotate {t : E} (ht : IsGaussPoint (K := K) r t)
    (hs : s ≤ r) {ζ : K} (hu : ‖ζ‖₊ = 1) (ha : ‖algebraMap K E ζ‖₊ = 1)
    (hc : ‖(algebraMap K E ζ - 1) * t‖₊ ≤ s) (f : TateDisk K r) :
    restrict hs (translateToGaussPoint ht (rotate hu f)) =
      affineRootRotation ha hc (restrict hs (translateToGaussPoint ht f)) := by
  let σ := (restrict (K := E) hs).comp (translateToGaussPoint ht)
  have hσ : Continuous σ := (continuous_restrict hs).comp (isometry_translateToGaussPoint ht).continuous
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
      exact isClosed_eq (hσ.comp (isometry_rotate hu).continuous)
        ((continuous_affineRootRotation ha hc).comp hσ)
  | ih P =>
      rw [rotate_coe]
      change restrict hs (translateToGaussPoint ht (ofPolynomial ((P : K[X]).comp (C ζ * X)))) =
        affineRootRotation ha hc (restrict hs (translateToGaussPoint ht (ofPolynomial (P : K[X]))))
      simp only [translateToGaussPoint_ofPolynomial]
      change restrict hs ((show GaussPolynomial E r from
        Polynomial.taylor t (((P : K[X]).comp (C ζ * X)).map (algebraMap K E))) : TateDisk E r) =
        affineRootRotation ha hc (restrict hs ((show GaussPolynomial E r from
          Polynomial.taylor t ((P : K[X]).map (algebraMap K E))) : TateDisk E r))
      rw [restrict_coe, restrict_coe, affineRootRotation_coe]
      apply congrArg ((↑) : GaussPolynomial E s → TateDisk E s)
      change Polynomial.taylor t (((P : K[X]).comp (C ζ * X)).map (algebraMap K E)) =
        (Polynomial.taylor t ((P : K[X]).map (algebraMap K E))).comp
          (affineRootCoordinate (algebraMap K E ζ) t)
      simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.taylor_apply, Polynomial.comp_assoc]
      congr 1
      simp only [affineRootCoordinate, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.C_comp,
        Polynomial.X_comp, map_mul, map_sub, map_one]
      ring

end EValuesFactorization.TateDisk
