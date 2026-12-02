import EValuesFactorization.TateInvariantBasis
import Mathlib.LinearAlgebra.Matrix.Basis

/-! A basis of invariant rows gives a normalized analytic gauge. -/

noncomputable section

open scoped NNReal PowerSeries Matrix

namespace EValuesFactorization.TateDisk

variable {K ι : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {ζ : K}

set_option maxHeartbeats 1300000 in
/-- The invariant row basis yields an analytic matrix unit whose constant
term is the identity and whose gauged solution descends to the power coordinate. -/
theorem exists_normalized_analyticGauge_with_covariance {m : ℕ} [Fact (0 < r ^ m)]
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hu : ‖ζ‖₊ = 1)
    (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hY : IsUnit Y) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) :
    ∃ H : (Matrix ι ι (TateDisk K r))ˣ,
      (evalAtZero r).mapMatrix (H : Matrix ι ι (TateDisk K r)) = 1 ∧
      (∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n
        (((taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) i j) = 0) ∧
      (rotate hu).mapMatrix (H : Matrix ι ι (TateDisk K r)) * B = H := by
  obtain ⟨b, hb⟩ := exists_invariantBasis_of_rotationTransport hζ hm hu B Y hY hY₀ hBY
  let S := TateDisk K r
  let s := Pi.basisFun S ι
  let H₀ : Matrix ι ι S := (s.toMatrix b)ᵀ
  have hRows (i j : ι) : H₀ i j = b i j := by
    change (s.toMatrix b) j i = b i j
    rw [Basis.toMatrix_apply, Pi.basisFun_repr]
  have hHUnit : IsUnit H₀ := by
    letI : Invertible (s.toMatrix b) := s.invertibleToMatrix b
    apply (Matrix.isUnit_iff_isUnit_det H₀).mpr
    change IsUnit ((s.toMatrix b)ᵀ.det)
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible (s.toMatrix b))
  have hInv : (rotate hu).mapMatrix H₀ * B = H₀ := by
    apply Matrix.ext
    intro i j
    change (∑ k, rotate hu (H₀ i k) * B k j) = H₀ i j
    simp only [hRows]
    exact congrFun (hb i) j
  obtain ⟨U, hU⟩ := hHUnit
  let e : Matrix ι ι S →+* Matrix ι ι K := (evalAtZero r).mapMatrix
  let c : K →+* S := algebraMap K S
  let W := Units.map e.toMonoidHom U
  let V := Units.map c.mapMatrix.toMonoidHom W⁻¹
  let H : (Matrix ι ι S)ˣ := V * U
  have hEvalC (Q : Matrix ι ι K) : e (c.mapMatrix Q) = Q := by
    apply Matrix.ext
    intro i j
    change evalAtZero r (algebraMap K S (Q i j)) = _
    rw [← constantCoeff_taylor, taylor_algebraMap, PowerSeries.constantCoeff_C]
  have hH₀ : e (H : Matrix ι ι S) = 1 := by
    change e ((V : Matrix ι ι S) * (U : Matrix ι ι S)) = 1
    rw [map_mul]
    change e (c.mapMatrix (↑W⁻¹ : Matrix ι ι K)) * (W : Matrix ι ι K) = 1
    rw [hEvalC, W.inv_mul]
  have hFixedC (a : K) : rotate hu (c a) = c a := by
    apply taylor_injective r
    change taylor r (rotate hu (algebraMap K S a)) = taylor r (algebraMap K S a)
    rw [taylor_rotate, taylor_algebraMap]
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    cases n <;> simp
  have hV : (rotate hu).mapMatrix (V : Matrix ι ι S) = V :=
    Matrix.ext fun i j => hFixedC ((↑W⁻¹ : Matrix ι ι K) i j)
  have hH : (rotate hu).mapMatrix (H : Matrix ι ι S) * B = H := by
    change (rotate hu).mapMatrix ((V : Matrix ι ι S) * (U : Matrix ι ι S)) * B =
      (V : Matrix ι ι S) * (U : Matrix ι ι S)
    rw [map_mul, hV, hU, mul_assoc, hInv]
  let T := taylor (K := K) r
  let F : Matrix ι ι S := H
  let Z := T.mapMatrix F * Y
  have hRot : (PowerSeries.rescale ζ).mapMatrix (T.mapMatrix F) =
      T.mapMatrix ((rotate hu).mapMatrix F) :=
    Matrix.ext fun i j => (taylor_rotate hu (F i j)).symm
  have hZ : (PowerSeries.rescale ζ).mapMatrix Z = Z := by
    change (PowerSeries.rescale ζ).mapMatrix (T.mapMatrix F * Y) = T.mapMatrix F * Y
    rw [map_mul, hRot, ← hBY, ← mul_assoc, ← map_mul, hH]
  refine ⟨H, hH₀, (fun i j n hn => ?_), hH⟩
  have h := congrArg (fun A : Matrix ι ι K⟦X⟧ => PowerSeries.coeff K n (A i j)) hZ
  change PowerSeries.coeff K n (PowerSeries.rescale ζ (Z i j)) =
    PowerSeries.coeff K n (Z i j) at h
  rw [PowerSeries.coeff_rescale] at h
  have hZero : (ζ ^ n - 1) * PowerSeries.coeff K n (Z i j) = 0 := by rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr fun h => hn
    ((hζ.pow_eq_one_iff_dvd n).mp h))

/-- The normalized analytic gauge gives a solution supported in degrees
divisible by the cover degree. -/
theorem exists_normalized_analyticGauge_of_rotationTransport {m : ℕ} [Fact (0 < r ^ m)]
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hu : ‖ζ‖₊ = 1)
    (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hY : IsUnit Y) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y) :
    ∃ H : (Matrix ι ι (TateDisk K r))ˣ,
      (evalAtZero r).mapMatrix (H : Matrix ι ι (TateDisk K r)) = 1 ∧
      ∀ i j n, ¬ m ∣ n → PowerSeries.coeff K n
        (((taylor r).mapMatrix (H : Matrix ι ι (TateDisk K r)) * Y) i j) = 0 := by
  obtain ⟨H, hH, hSupport, _⟩ :=
    exists_normalized_analyticGauge_with_covariance hζ hm hu B Y hY hY₀ hBY
  exact ⟨H, hH, hSupport⟩

end EValuesFactorization.TateDisk
