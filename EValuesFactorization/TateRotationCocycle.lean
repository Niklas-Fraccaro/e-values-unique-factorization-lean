import EValuesFactorization.TateDiskRotation
import EValuesFactorization.TateDiskPowerDescent
import EValuesFactorization.TateDiskUnits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Analytic rotation transports are invertible and satisfy the cyclic cocycle. -/

noncomputable section

open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {ζ : K}

/-- Iterate an analytic transport by rotating the preceding product and then
multiplying on the right by the generator. -/
def rotationTransportIterate (hu : ‖ζ‖₊ = 1) (B : Matrix ι ι (TateDisk K r)) :
    ℕ → Matrix ι ι (TateDisk K r)
  | 0 => 1
  | n + 1 => (rotate hu).mapMatrix (rotationTransportIterate hu B n) * B

private theorem taylor_mapMatrix_rotate (hu : ‖ζ‖₊ = 1) (A : Matrix ι ι (TateDisk K r)) :
    (taylor r).mapMatrix ((rotate hu).mapMatrix A) =
      (PowerSeries.rescale ζ).mapMatrix ((taylor r).mapMatrix A) :=
  Matrix.ext fun i j => taylor_rotate hu (A i j)

/-- The analytic iterates transport the formal reduction by the respective
powers of the rotation. -/
theorem taylor_rotationTransportIterate_mul (hu : ‖ζ‖₊ = 1)
    (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) (n : ℕ) :
    (taylor r).mapMatrix (rotationTransportIterate hu B n) * Y =
      (PowerSeries.rescale (ζ ^ n)).mapMatrix Y := by
  induction n with
  | zero =>
    rw [rotationTransportIterate, map_one, one_mul, pow_zero, PowerSeries.rescale_one]
    rfl
  | succ n ih =>
    rw [rotationTransportIterate, map_mul, taylor_mapMatrix_rotate, mul_assoc, hBY, ← map_mul, ih]
    apply Matrix.ext
    intro i j
    change PowerSeries.rescale ζ (PowerSeries.rescale (ζ ^ n) (Y i j)) =
      PowerSeries.rescale (ζ ^ (n + 1)) (Y i j)
    rw [PowerSeries.rescale_rescale, pow_succ]

/-- The transport around a full cycle is the identity on the closed disk. -/
theorem rotationTransportIterate_eq_one (hu : ‖ζ‖₊ = 1) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hY : IsUnit Y)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) :
    rotationTransportIterate hu B m = 1 := by
  have hInjective : Function.Injective ((taylor r).mapMatrix : Matrix ι ι (TateDisk K r) →+* _) :=
    Matrix.map_injective (taylor_injective r)
  apply hInjective
  rw [map_one]
  apply hY.mul_right_cancel
  rw [one_mul, taylor_rotationTransportIterate_mul hu B Y hBY, hζ.pow_eq_one, PowerSeries.rescale_one]
  rfl

omit [CompleteSpace K] in
/-- A transport satisfying the cyclic identity is itself a matrix unit on
the whole closed disk. -/
theorem isUnit_of_rotationTransportIterate_eq_one (hu : ‖ζ‖₊ = 1)
    (B : Matrix ι ι (TateDisk K r)) {m : ℕ} (hm : 0 < m)
    (h : rotationTransportIterate hu B m = 1) : IsUnit B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let A := (rotate hu).mapMatrix (rotationTransportIterate hu B n)
  change A * B = 1 at h
  apply (Matrix.isUnit_iff_isUnit_det B).mpr
  apply isUnit_of_mul_isUnit_left (y := A.det)
  rw [mul_comm, ← Matrix.det_mul, h, Matrix.det_one]
  exact isUnit_one

/-- A normalized reduction gives identity inertia at the center. -/
theorem evalAtZero_of_taylor_rotationTransport_mul (B : Matrix ι ι (TateDisk K r))
    (Y : Matrix ι ι K⟦X⟧) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) :
    (evalAtZero r).mapMatrix B = 1 := by
  let e : Matrix ι ι K⟦X⟧ →+* Matrix ι ι K := (PowerSeries.constantCoeff K).mapMatrix
  have he (A : Matrix ι ι K⟦X⟧) : e ((PowerSeries.rescale ζ).mapMatrix A) = e A := by
    apply Matrix.ext
    intro i j
    change PowerSeries.constantCoeff K (PowerSeries.rescale ζ (A i j)) =
      PowerSeries.constantCoeff K (A i j)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale, pow_zero, one_mul]
  have hConst := congrArg e hBY
  change e Y = 1 at hY₀
  rw [map_mul, he, hY₀, mul_one] at hConst
  have hTaylor : e ((taylor r).mapMatrix B) = (evalAtZero r).mapMatrix B :=
    Matrix.ext fun i j => constantCoeff_taylor r (B i j)
  rwa [hTaylor] at hConst

/-- Invariant analytic functions are precisely the functions in the power
coordinate. -/
theorem rotate_eq_self_iff_mem_range_expand (hu : ‖ζ‖₊ = 1) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) [Fact (0 < r ^ m)] (a : TateDisk K r) :
    rotate hu a = a ↔ a ∈ Set.range (expand K r m hm) := by
  rw [mem_range_expand_iff hm]
  constructor
  · intro h n hn
    have hCoeff := congrArg (fun b => PowerSeries.coeff K n (taylor r b)) h
    change PowerSeries.coeff K n (taylor r (rotate hu a)) =
      PowerSeries.coeff K n (taylor r a) at hCoeff
    rw [taylor_rotate, PowerSeries.coeff_rescale] at hCoeff
    have hZero : (ζ ^ n - 1) * PowerSeries.coeff K n (taylor r a) = 0 := by
      rw [sub_mul, one_mul, hCoeff, sub_self]
    exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr fun h => hn
      ((hζ.pow_eq_one_iff_dvd n).mp h))
  · intro h
    apply taylor_injective r
    rw [taylor_rotate]
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale]
    by_cases hn : m ∣ n
    · rw [(hζ.pow_eq_one_iff_dvd n).mpr hn, one_mul]
    · rw [h n hn, mul_zero]

end EValuesFactorization.TateDisk
