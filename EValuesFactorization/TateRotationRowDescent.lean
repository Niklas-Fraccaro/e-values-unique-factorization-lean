import EValuesFactorization.CyclicCoordinateDescent
import EValuesFactorization.TateRotationCocycle

/-! The cyclic action on analytic rows has a coordinate decomposition when
the transport has trivial inertia at the center. -/

noncomputable section

open Matrix
open scoped NNReal PowerSeries

namespace EValuesFactorization.TateDisk

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype ι] [DecidableEq ι] {r : ℝ≥0} [Fact (0 < r)] {ζ : K}

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem formalRescale_C (a : K) :
    PowerSeries.rescale ζ (PowerSeries.C K a) = PowerSeries.C K a := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  cases n <;> simp

private theorem rotate_algebraMap (hu : ‖ζ‖₊ = 1) (a : K) :
    rotate hu (algebraMap K (TateDisk K r) a) = algebraMap K (TateDisk K r) a := by
  apply taylor_injective r
  rw [taylor_rotate, taylor_algebraMap, formalRescale_C]

private theorem rotate_coordinate (hu : ‖ζ‖₊ = 1) :
    rotate hu (coordinate (K := K) r) = ζ • coordinate r := by
  apply taylor_injective r
  have hCoord : taylor r (coordinate (K := K) r) = PowerSeries.X :=
    (taylor_coe r (show GaussPolynomial K r from Polynomial.X)).trans Polynomial.coe_X
  rw [taylor_rotate, Algebra.smul_def, map_mul, taylor_algebraMap, hCoord, PowerSeries.rescale_X]

private theorem evalAtZero_rotate (hu : ‖ζ‖₊ = 1) (a : TateDisk K r) :
    evalAtZero r (rotate hu a) = evalAtZero r a := by
  rw [← constantCoeff_taylor, taylor_rotate, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylor]

/-- Rotate the entries of a row and transport it back by the analytic matrix. -/
def rotationTransportRow (hu : ‖ζ‖₊ = 1) (B : Matrix ι ι (TateDisk K r)) :
    (ι → TateDisk K r) →ₗ[K] (ι → TateDisk K r) where
  toFun v := (rotate hu ∘ v) ᵥ* B
  map_add' v w := by
    funext j
    simp [Matrix.vecMul, dotProduct, Function.comp_def, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp [Matrix.vecMul, dotProduct, Function.comp_def, Algebra.smul_def,
      rotate_algebraMap hu, mul_assoc, Finset.mul_sum]

/-- Multiplication of an analytic row by the disk coordinate. -/
def coordinateRow : (ι → TateDisk K r) →ₗ[K] (ι → TateDisk K r) where
  toFun v j := coordinate r * v j
  map_add' v w := by funext j; simp [mul_add]
  map_smul' a v := by funext j; simp [Algebra.smul_def, mul_left_comm]

set_option maxHeartbeats 1300000 in
/-- The row action decomposes uniquely into coordinate powers of invariant
rows when its formal transport comes from a normalized reduction. -/
theorem existsUnique_coordinateRows_of_rotationTransport [CharZero K] (hu : ‖ζ‖₊ = 1) {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (B : Matrix ι ι (TateDisk K r)) (Y : Matrix ι ι K⟦X⟧)
    (hY : IsUnit Y) (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hBY : (taylor r).mapMatrix B * Y = (PowerSeries.rescale ζ).mapMatrix Y)
    (v : ι → TateDisk K r) :
    ∃! w : Fin m → (ι → TateDisk K r), (∀ n, rotationTransportRow hu B (w n) = w n) ∧
      (∑ n : Fin m, (coordinateRow (K := K) (r := r) ^ (n : ℕ)) (w n)) = v := by
  classical
  let V := ι → TateDisk K r
  let τ : V →ₗ[K] V := rotationTransportRow hu B
  let C : V →ₗ[K] V := coordinateRow
  let y (v : V) := (taylor r ∘ v) ᵥ* Y
  have hInjectiveY : Function.Injective y := by
    intro a b hab
    obtain ⟨u, huY⟩ := hY
    have h := congrArg (fun z : ι → K⟦X⟧ => z ᵥ* (↑u⁻¹ : Matrix ι ι K⟦X⟧)) hab
    change (taylor r ∘ a) ᵥ* Y ᵥ* (↑u⁻¹ : Matrix ι ι K⟦X⟧) =
      (taylor r ∘ b) ᵥ* Y ᵥ* (↑u⁻¹ : Matrix ι ι K⟦X⟧) at h
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← huY, u.mul_inv, Matrix.vecMul_one,
      Matrix.vecMul_one] at h
    exact funext fun i => taylor_injective r (congrFun h i)
  have hYτ (a : V) : y (τ a) = PowerSeries.rescale ζ ∘ y a := by
    have ht : taylor r ∘ τ a = (PowerSeries.rescale ζ ∘ (taylor r ∘ a)) ᵥ* (taylor r).mapMatrix B := by
      funext i
      change taylor r (((rotate hu ∘ a) ᵥ* B) i) = _
      rw [RingHom.map_vecMul]
      simp only [Function.comp_def, taylor_rotate, RingHom.mapMatrix_apply]
    change (taylor r ∘ τ a) ᵥ* Y = _
    rw [ht, Matrix.vecMul_vecMul, hBY]
    exact funext fun i => (RingHom.map_vecMul (PowerSeries.rescale ζ) Y (taylor r ∘ a) i).symm
  have hPeriod : τ ^ m = 1 := by
    apply LinearMap.ext
    intro a
    apply hInjectiveY
    have hIter (n : ℕ) : y ((τ ^ n) a) = PowerSeries.rescale (ζ ^ n) ∘ y a := by
      induction n with
      | zero => rw [pow_zero, pow_zero, PowerSeries.rescale_one]; rfl
      | succ n ih =>
        rw [pow_succ']
        change y (τ ((τ ^ n) a)) = _
        rw [hYτ, ih]
        funext i
        simpa only [Function.comp_def, pow_succ] using
          (PowerSeries.rescale_rescale (y a i) (ζ ^ n) ζ)
    simpa only [hζ.pow_eq_one, PowerSeries.rescale_one] using hIter m
  have hInjectiveC : Function.Injective C := by
    intro a b hab
    have hne : coordinate (K := K) r ≠ 0 := by
      intro hz
      have h := norm_coordinate (K := K) (r := r)
      rw [hz, norm_zero] at h
      exact (NNReal.coe_pos.mpr (Fact.out : 0 < r)).ne' h.symm
    exact funext fun i => mul_left_cancel₀ hne (congrFun hab i)
  have hWeight (a : V) : τ (C a) = ζ • C (τ a) := by
    let c : TateDisk K r := coordinate r
    have hRot : rotate hu ∘ C a = (ζ • c) • (rotate hu ∘ a) := by
      funext i
      change rotate hu (c * a i) = (ζ • c) * rotate hu (a i)
      rw [map_mul, rotate_coordinate hu]
    change (rotate hu ∘ C a) ᵥ* B = ζ • C ((rotate hu ∘ a) ᵥ* B)
    rw [hRot, Matrix.vecMul_smul]
    funext i
    change (ζ • c) * (((rotate hu ∘ a) ᵥ* B) i) =
      ζ • (c * (((rotate hu ∘ a) ᵥ* B) i))
    exact smul_mul_assoc _ _ _
  have hCenter := evalAtZero_of_taylor_rotationTransport_mul B Y hY₀ hBY
  have hTrivial (a : V) : τ a - a ∈ LinearMap.range C := by
    have hdvd (i : ι) : coordinate (K := K) r ∣ (τ a - a) i := by
      apply (coordinate_dvd_iff_evalAtZero r _).mpr
      change evalAtZero r (((rotate hu ∘ a) ᵥ* B) i - a i) = 0
      rw [map_sub, RingHom.map_vecMul]
      have he : evalAtZero r ∘ (rotate hu ∘ a) = evalAtZero r ∘ a :=
        funext fun i => evalAtZero_rotate hu (a i)
      change (((evalAtZero r ∘ (rotate hu ∘ a)) ᵥ* (evalAtZero r).mapMatrix B) i) -
        evalAtZero r (a i) = 0
      rw [he, hCenter, Matrix.vecMul_one]
      exact sub_self _
    choose b hb using hdvd
    exact ⟨b, funext fun i => (hb i).symm⟩
  obtain ⟨w, hw, hwSum⟩ := exists_sum_coordinatePow_invariants hζ hm τ C hPeriod hInjectiveC
    hWeight hTrivial v
  refine ⟨w, ⟨hw, hwSum⟩, ?_⟩
  rintro w' ⟨hw', hwSum'⟩
  have hd (n : Fin m) : τ (w' n - w n) = w' n - w n := by rw [map_sub, hw', hw]
  have hzero : (∑ n : Fin m, (C ^ (n : ℕ)) (w' n - w n)) = 0 := by
    change (∑ n : Fin m, (C ^ (n : ℕ)) (w' n)) = v at hwSum'
    simp_rw [map_sub]
    rw [Finset.sum_sub_distrib, hwSum', hwSum, sub_self]
  exact funext fun n => sub_eq_zero.mp
    (sum_coordinatePow_invariants_eq_zero hζ τ C hInjectiveC hWeight _ hd hzero n)

end EValuesFactorization.TateDisk
