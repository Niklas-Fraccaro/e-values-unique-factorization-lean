import EValuesFactorization.FrobeniusLocalCoordinate
import EValuesFactorization.TateDiskRotation
import EValuesFactorization.TateDiskShift
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Polynomial invariants of the local affine root action are polynomials
in the local Frobenius coordinate. -/

noncomputable section

open Polynomial
open scoped NNReal

namespace EValuesFactorization.TateDisk

variable {K : Type*} [NontriviallyNormedField K]

/-- The polynomial map `u ↦ ζ (t + u) - t` of the root action in local coordinates. -/
def affineRootCoordinate (ζ t : K) : K[X] :=
  C ζ * X + C ((ζ - 1) * t)

@[simp] theorem affineRootCoordinate_one (t : K) : affineRootCoordinate (1 : K) t = X := by
  simp [affineRootCoordinate]

theorem affineRootCoordinate_comp (a b t : K) :
    (affineRootCoordinate a t).comp (affineRootCoordinate b t) = affineRootCoordinate (a * b) t := by
  rw [affineRootCoordinate, add_comp, mul_comp, C_comp, X_comp, C_comp]
  simp only [affineRootCoordinate, map_mul, map_sub, map_one]
  ring

private theorem affineRootCoordinate_comp_shift (ζ t : K) :
    (affineRootCoordinate ζ t).comp (X - C t) = (X - C t).comp (C ζ * X) := by
  rw [affineRootCoordinate, add_comp, mul_comp, C_comp, X_comp, C_comp, sub_comp, X_comp, C_comp]
  rw [map_mul, map_sub, map_one]
  ring

/-- The power coordinate is independent of the chosen root. -/
theorem frobeniusLocalCoordinate_comp_affineRootCoordinate {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (t : K) :
    (frobeniusLocalCoordinate m t).comp (affineRootCoordinate ζ t) = frobeniusLocalCoordinate m t := by
  have h : affineRootCoordinate ζ t + C t = C ζ * (X + C t) := by
    rw [affineRootCoordinate, map_mul, map_sub, map_one]
    ring
  rw [frobeniusLocalCoordinate, sub_comp, pow_comp, add_comp, X_comp, C_comp, C_comp,
    h, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]

/-- Every polynomial fixed by the local affine root action factors through
the centered power coordinate. -/
theorem exists_polynomial_comp_frobeniusLocalCoordinate_of_affineRootFixed
    {m : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (t : K) (Q : K[X])
    (hQ : Q.comp (affineRootCoordinate ζ t) = Q) :
    ∃ A : K[X], A.comp (frobeniusLocalCoordinate m t) = Q := by
  let Z := Q.comp (X - C t)
  have hZ : Z.comp (C ζ * X) = Z := by
    change (Q.comp (X - C t)).comp (C ζ * X) = Q.comp (X - C t)
    rw [comp_assoc, ← affineRootCoordinate_comp_shift, ← comp_assoc, hQ]
  have hCoe (n : ℕ) (hn : ¬ m ∣ n) : Z.coeff n = 0 := by
    have h := congrArg (fun P : K[X] => P.coeff n) hZ
    change (Z.comp (C ζ * X)).coeff n = Z.coeff n at h
    rw [coeff_comp_C_mul_X] at h
    have hZero : (ζ ^ n - 1) * Z.coeff n = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr fun h => hn
      ((hζ.pow_eq_one_iff_dvd n).mp h))
  let B := Z.contract m
  have hB : Polynomial.expand K m B = Z := by
    apply Polynomial.ext
    intro n
    by_cases hn : m ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [Polynomial.coeff_expand_mul' hm, Polynomial.coeff_contract hm.ne', Nat.mul_comm k m]
    · rw [Polynomial.coeff_expand hm, if_neg hn, hCoe n hn]
  have hT : (X + C (t ^ m)).comp (frobeniusLocalCoordinate m t) = (X + C t) ^ m := by
    rw [add_comp, X_comp, C_comp, frobeniusLocalCoordinate, sub_add_cancel]
  have hT' : (X - C t).comp (X + C t) = X := by
    rw [sub_comp, X_comp, C_comp, add_sub_cancel_right]
  have hPow : (X ^ m : K[X]).comp (X + C t) = (X + C t) ^ m := by
    rw [pow_comp, X_comp]
  refine ⟨B.comp (X + C (t ^ m)), ?_⟩
  rw [comp_assoc, hT, ← hPow, ← comp_assoc,
    ← Polynomial.expand_eq_comp_X_pow, hB]
  change (Q.comp (X - C t)).comp (X + C t) = Q
  rw [comp_assoc, hT', comp_X]

variable [IsUltrametricDist K] {s : ℝ≥0} [Fact (0 < s)] {ζ : K}

/-- Affine rotation on the closed local disk, when its translation has norm
at most the disk radius. -/
def affineRootRotation (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s) :
    TateDisk K s →+* TateDisk K s :=
  (rotate hu).comp (shift hc).toRingHom

theorem continuous_affineRootRotation (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s) :
    Continuous (affineRootRotation hu hc) :=
  (isometry_rotate hu).continuous.comp (continuous_shift hc)

@[simp] theorem affineRootRotation_coe (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (Q : GaussPolynomial K s) :
    affineRootRotation hu hc (Q : TateDisk K s) =
      (↑(show GaussPolynomial K s from (Q : K[X]).comp (affineRootCoordinate ζ t)) : TateDisk K s) := by
  change rotate hu (shift hc (Q : TateDisk K s)) = _
  rw [shift_coe, rotate_coe]
  congr 1
  change (Polynomial.taylor ((ζ - 1) * t) (Q : K[X])).comp (C ζ * X) =
    (Q : K[X]).comp (affineRootCoordinate ζ t)
  rw [Polynomial.taylor_apply, comp_assoc, add_comp, X_comp, C_comp, affineRootCoordinate]

theorem iterate_affineRootRotation_coe (hu : ‖ζ‖₊ = 1) {t : K} (hc : ‖(ζ - 1) * t‖₊ ≤ s)
    (Q : GaussPolynomial K s) (n : ℕ) :
    ((affineRootRotation hu hc)^[n]) (Q : TateDisk K s) =
      (↑(show GaussPolynomial K s from (Q : K[X]).comp (affineRootCoordinate (ζ ^ n) t)) : TateDisk K s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, affineRootRotation_coe]
    congr 1
    change ((Q : K[X]).comp (affineRootCoordinate (ζ ^ n) t)).comp (affineRootCoordinate ζ t) =
      (Q : K[X]).comp (affineRootCoordinate (ζ ^ (n + 1)) t)
    rw [comp_assoc, affineRootCoordinate_comp, pow_succ]

/-- The local power coordinate is invariant under the affine root action. -/
theorem affineRootRotation_frobeniusLocalCoordinate (hu : ‖ζ‖₊ = 1) {t : K}
    (hc : ‖(ζ - 1) * t‖₊ ≤ s) {m : ℕ} (hζ : IsPrimitiveRoot ζ m) :
    affineRootRotation hu hc (↑(show GaussPolynomial K s from frobeniusLocalCoordinate m t) : TateDisk K s) =
      ↑(show GaussPolynomial K s from frobeniusLocalCoordinate m t) := by
  rw [affineRootRotation_coe]
  exact congrArg ((↑) : GaussPolynomial K s → TateDisk K s)
    (frobeniusLocalCoordinate_comp_affineRootCoordinate hζ t)

end EValuesFactorization.TateDisk
