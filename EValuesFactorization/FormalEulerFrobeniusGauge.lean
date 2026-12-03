import EValuesFactorization.EulerPowerDescent

/-! Normalized formal factorization and connection descent in a power variable. -/

noncomputable section

open StrictEUnit
open scoped PowerSeries LaurentSeries

namespace EValuesFactorization

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- Expand a formal power series by multiplying its degrees by `p`. -/
def upsamplePowerSeries (p : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk (fun n => if p ∣ n then PowerSeries.coeff K (n / p) f else 0)

/-- The coefficient of an expanded series in a degree divisible by `p`. -/
theorem coeff_upsample_of_dvd (hp : 0 < p) (f : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff K (p * n) (upsamplePowerSeries p f) = PowerSeries.coeff K n f := by
  rw [upsamplePowerSeries, PowerSeries.coeff_mk, if_pos (dvd_mul_right p n), Nat.mul_comm p n,
    Nat.mul_div_cancel _ hp]

/-- The expanded series has no coefficient in a degree prime to `p`. -/
theorem coeff_upsample_of_not_dvd (f : K⟦X⟧) {n : ℕ} (hn : ¬ p ∣ n) :
    PowerSeries.coeff K n (upsamplePowerSeries p f) = 0 := by
  rw [upsamplePowerSeries, PowerSeries.coeff_mk, if_neg hn]

private theorem downsample_upsample (hp : 0 < p) (f : K⟦X⟧) :
    downsamplePowerSeries p (upsamplePowerSeries p f) = f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_downsamplePowerSeries, coeff_upsample_of_dvd hp]

private theorem expand_upsample (hp : 0 < p) (f : K⟦X⟧) :
    TateDisk.formalLaurentExpand K p hp (f : K⸨X⸩) = (upsamplePowerSeries p f : K⸨X⸩) := by
  simpa only [downsample_upsample hp] using
    formalLaurentExpand_downsamplePowerSeries hp (upsamplePowerSeries p f)
      (fun _ hn => coeff_upsample_of_not_dvd f hn)

private theorem isUnit_matrix_of_constantCoeff_eq_one (U : Matrix ι ι K⟦X⟧)
    (hU : (PowerSeries.constantCoeff K).mapMatrix U = 1) : IsUnit U := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det, hU, Matrix.det_one]
  exact isUnit_one

omit [DecidableEq ι] in
private theorem downsample_mul_matrix_upsample (hp : 0 < p) (A B : Matrix ι ι K⟦X⟧) :
    (A * B.map (upsamplePowerSeries p)).map (downsamplePowerSeries p) =
      A.map (downsamplePowerSeries p) * B := by
  ext i j : 1
  apply PowerSeries.ext
  intro n
  simp only [Matrix.map_apply, Matrix.mul_apply, coeff_downsamplePowerSeries, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (PowerSeries.coeff K n) (downsamplePowerSeries_mul_of_formalLaurentExpand hp
    (A i k) (B k j) (upsamplePowerSeries p (B k j)) (expand_upsample hp _))
  simpa only [coeff_downsamplePowerSeries] using h

private theorem coeff_zero_matrix_euler (A : Matrix ι ι K⟦X⟧) :
    (PowerSeries.constantCoeff K).mapMatrix (A.map powerSeriesEuler) = 0 := by
  ext i j : 1
  change PowerSeries.constantCoeff K (powerSeriesEuler (A i j)) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesEuler, Nat.cast_zero, zero_mul]

set_option maxHeartbeats 1500000 in
/-- The unique normalized factorization obtained by keeping the coefficients
in degrees divisible by the power degree gives a supported Euler connection.
The discarded degrees of the gauge are precisely the positive multiples of
the power degree. -/
theorem exists_normalized_formalEulerGauge_descent (hp : 0 < p)
    (G Y : Matrix ι ι K⟦X⟧) (M : Matrix ι ι K)
    (hY₀ : (PowerSeries.constantCoeff K).mapMatrix Y = 1)
    (hY : Y.map powerSeriesEuler = G * Y - Y * (PowerSeries.C K).mapMatrix M) :
    let Z := Y.map (downsamplePowerSeries p)
    ∃ V A D : Matrix ι ι K⟦X⟧,
      Y = V * Z.map (upsamplePowerSeries p) ∧
      V.map powerSeriesEuler + V * A = G * V ∧
      (PowerSeries.constantCoeff K).mapMatrix V = 1 ∧
      (PowerSeries.constantCoeff K).mapMatrix Z = 1 ∧
      (PowerSeries.constantCoeff K).mapMatrix A = M ∧
      (PowerSeries.constantCoeff K).mapMatrix G = M ∧
      (∀ m : ℕ, 0 < m → p ∣ m → ∀ i j, PowerSeries.coeff K m (V i j) = 0) ∧
      (∀ m : ℕ, ¬ p ∣ m → ∀ i j, PowerSeries.coeff K m (A i j) = 0) ∧
      (∀ i j, D i j = downsamplePowerSeries p (A i j)) ∧
      D * Z = (p : K) • Z.map powerSeriesEuler + Z * (PowerSeries.C K).mapMatrix M := by
  let c := PowerSeries.constantCoeff K
  let Z := Y.map (downsamplePowerSeries p)
  let W := Z.map (upsamplePowerSeries p)
  have hZ₀ : c.mapMatrix Z = 1 := by
    ext i j : 1
    change PowerSeries.constantCoeff K (downsamplePowerSeries p (Y i j)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_downsamplePowerSeries, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun Q : Matrix ι ι K => Q i j) hY₀
  have hW₀ : c.mapMatrix W = 1 := by
    ext i j : 1
    change PowerSeries.constantCoeff K (upsamplePowerSeries p (Z i j)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← Nat.mul_zero p,
      coeff_upsample_of_dvd hp, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrArg (fun Q : Matrix ι ι K => Q i j) hZ₀
  obtain ⟨w, hw⟩ := isUnit_matrix_of_constantCoeff_eq_one W hW₀
  let V := Y * (↑w⁻¹ : Matrix ι ι K⟦X⟧)
  have hVW : V * W = Y := by
    rw [show V = Y * (↑w⁻¹ : Matrix ι ι K⟦X⟧) from rfl, ← hw, mul_assoc, w.inv_mul, mul_one]
  have hV₀ : c.mapMatrix V = 1 := by
    have h := congrArg c.mapMatrix hVW
    change c.mapMatrix Y = 1 at hY₀
    simpa only [map_mul, hW₀, hY₀, mul_one] using h
  obtain ⟨v, hv⟩ := isUnit_matrix_of_constantCoeff_eq_one V hV₀
  let A := (↑v⁻¹ : Matrix ι ι K⟦X⟧) * (G * V - V.map powerSeriesEuler)
  have hVA : V * A = G * V - V.map powerSeriesEuler := by
    rw [show A = (↑v⁻¹ : Matrix ι ι K⟦X⟧) * _ from rfl, ← mul_assoc, ← hv, v.mul_inv, one_mul]
  have hEq : V.map powerSeriesEuler + V * A = G * V := by rw [hVA, add_sub_cancel]
  have hG₀ : c.mapMatrix G = M := by
    have h := congrArg c.mapMatrix hY
    have hConst : c.mapMatrix ((PowerSeries.C K).mapMatrix M) = M := by
      ext i j : 1
      exact PowerSeries.constantCoeff_C _
    rw [coeff_zero_matrix_euler, map_sub, map_mul, map_mul, hY₀, hConst, mul_one, one_mul] at h
    exact sub_eq_zero.mp h.symm
  have hA₀ : c.mapMatrix A = M := by
    have h := congrArg c.mapMatrix hVA
    have hVder : c.mapMatrix (V.map powerSeriesEuler) = 0 := coeff_zero_matrix_euler V
    simpa only [map_mul, map_sub, hVder, hV₀, hG₀, one_mul, mul_one, sub_zero] using h
  have hContract : V.map (downsamplePowerSeries p) = 1 := by
    have h := congrArg (fun Q : Matrix ι ι K⟦X⟧ => Q.map (downsamplePowerSeries p)) hVW
    change (V * Z.map (upsamplePowerSeries p)).map (downsamplePowerSeries p) = Z at h
    rw [downsample_mul_matrix_upsample hp] at h
    exact (isUnit_matrix_of_constantCoeff_eq_one Z hZ₀).mul_right_cancel (h.trans (one_mul Z).symm)
  have hVSupp (m : ℕ) (hm : 0 < m) (hm' : p ∣ m) (i j : ι) :
      PowerSeries.coeff K m (V i j) = 0 := by
    obtain ⟨k, rfl⟩ := hm'
    have hk : k ≠ 0 := fun h => by simp [h] at hm
    have h := congrArg (fun Q : Matrix ι ι K⟦X⟧ => PowerSeries.coeff K k (Q i j)) hContract
    change PowerSeries.coeff K k (downsamplePowerSeries p (V i j)) =
      PowerSeries.coeff K k ((1 : Matrix ι ι K⟦X⟧) i j) at h
    rw [coeff_downsamplePowerSeries, Matrix.one_apply] at h
    simpa [apply_ite (PowerSeries.coeff K k), PowerSeries.coeff_one, hk] using h
  have hW_eq : A * W = W.map powerSeriesEuler + W * (PowerSeries.C K).mapMatrix M := by
    apply (isUnit_matrix_of_constantCoeff_eq_one V hV₀).mul_left_cancel
    rw [← mul_assoc V A W, hVA, sub_mul, mul_assoc G V W, mul_add, ← mul_assoc V W _]
    apply sub_eq_iff_eq_add.mpr
    have hDer : V.map powerSeriesEuler * W + V * W.map powerSeriesEuler =
        G * (V * W) - (V * W) * (PowerSeries.C K).mapMatrix M := by
      rw [← powerSeriesEuler_matrix_mul, hVW, hY]
    calc
      _ = (G * (V * W) - (V * W) * (PowerSeries.C K).mapMatrix M) +
          (V * W) * (PowerSeries.C K).mapMatrix M := (sub_add_cancel _ _).symm
      _ = _ := by rw [← hDer]; abel
  obtain ⟨D, hD, hExpand⟩ := exists_formalEulerConnection_descent hp W A M hW₀
    (fun i j n hn => coeff_upsample_of_not_dvd (Z i j) hn) hW_eq
  have hW_down : W.map (downsamplePowerSeries p) = Z :=
    Matrix.ext fun i j => downsample_upsample hp (Z i j)
  have hD_down (i j : ι) : D i j = downsamplePowerSeries p (A i j) := by
    apply PowerSeries.ext
    intro n
    have h := TateDisk.formalLaurentExpand_coeff_mul p hp (D i j : K⸨X⸩) (n : ℤ)
    rw [hExpand i j, ← Nat.cast_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe] at h
    simpa only [Int.natCast_nonneg, not_false_eq_true, if_false, Int.natAbs_natCast,
      coeff_downsamplePowerSeries] using h.symm
  have hASupp (m : ℕ) (hm : ¬ p ∣ m) (i j : ι) :
      PowerSeries.coeff K m (A i j) = 0 := by
    have hm' : (m : ℤ) ∉ Set.range (fun j : ℤ => (p : ℤ) * j) := by
      rintro ⟨j, hj⟩
      apply hm
      exact ⟨j.natAbs, by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hj.symm⟩
    have h := TateDisk.formalLaurentExpand_coeff_notin_range p hp (D i j : K⸨X⸩) hm'
    rw [hExpand i j, PowerSeries.coeff_coe] at h
    simpa only [Int.natCast_nonneg, not_false_eq_true, if_false, Int.natAbs_natCast] using h
  refine ⟨V, A, D, hVW.symm, hEq, hV₀, hZ₀, hA₀, hG₀, hVSupp, hASupp, hD_down, ?_⟩
  change D * Z = _
  change D * (W.map (downsamplePowerSeries p)) =
    (p : K) • (W.map (downsamplePowerSeries p)).map powerSeriesEuler +
      W.map (downsamplePowerSeries p) * (PowerSeries.C K).mapMatrix M at hD
  rw [hW_down] at hD
  exact hD

end EValuesFactorization
