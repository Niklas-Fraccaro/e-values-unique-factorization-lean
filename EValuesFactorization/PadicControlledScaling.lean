import EValuesFactorization.PadicFiniteExtension

/-! Norms of algebraic scalings close enough to an arbitrary ordinary radius. -/

noncomputable section

namespace EValuesFactorization

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- In a finite coefficient extension one can center the unit scale strictly
inside a prescribed radius. Across a finite prefix, the discrepancy between
the chosen scale and the prescribed radius costs at most one power of `p`. -/
theorem exists_powerRoot_norm_lt_with_prefix_control (p n : ℕ)
    [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {R : ℝ} (hR₀ : 0 < R) (hR₁ : R ≤ 1) :
    ∃ k : ℕ,
      let L := PowerRootExtension K ((p : K) ^ k) (n + 1)
      letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
      ∃ a : L, 0 < ‖a‖ ∧ ‖a‖ < R ∧ ∀ m ≤ n, R ^ m / (p : ℝ) ≤ ‖a‖ ^ m := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  let θ := (p : ℝ)⁻¹
  have hθ₀ : 0 < θ := inv_pos.mpr hp₀
  have hθ₁ : θ < 1 := inv_lt_one_of_one_lt₀ hp
  let hPow := exists_pow_lt_of_lt_one (pow_pos hR₀ (n + 1)) hθ₁
  let k := Nat.find hPow
  have hk : θ ^ k < R ^ (n + 1) := Nat.find_spec hPow
  have hk₀ : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hk
    exact (not_lt_of_ge (pow_le_one₀ hR₀.le hR₁)) hk
  have hPrev : R ^ (n + 1) ≤ θ ^ (k - 1) :=
    le_of_not_gt (Nat.find_min hPow (Nat.sub_lt hk₀ zero_lt_one))
  let L := PowerRootExtension K ((p : K) ^ k) (n + 1)
  letI : NontriviallyNormedField L := finitePadicExtensionNormedField (K := K) (L := L) p
  letI : NormedAlgebra K L := finitePadicExtensionNormedAlgebra p
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨a, ha⟩ := exists_pow_eq_powerRootExtension K ((p : K) ^ k) (Nat.succ_pos n)
  change a ^ (n + 1) = algebraMap K L ((p : K) ^ k) at ha
  have haNorm : ‖a‖ ^ (n + 1) = θ ^ k := by
    rw [← norm_pow, ha, norm_algebraMap', norm_pow, ← map_natCast (algebraMap ℚ_[p] K),
      norm_algebraMap', padicNormE.norm_p]
  have ha₀ : 0 < ‖a‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [h, norm_zero, zero_pow (Nat.succ_ne_zero n)] at haNorm
    exact (pow_pos hθ₀ k).ne' haNorm.symm
  have haR : ‖a‖ < R := by
    by_contra! h
    exact (not_le_of_gt (haNorm.trans_lt hk)) (pow_le_pow_left₀ hR₀.le h _)
  have hLower : θ ≤ (‖a‖ / R) ^ (n + 1) := by
    rw [div_pow, le_div_iff₀ (pow_pos hR₀ _), haNorm, mul_comm]
    calc
      _ ≤ θ ^ (k - 1) * θ := mul_le_mul_of_nonneg_right hPrev hθ₀.le
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk₀)]
  refine ⟨k, a, ha₀, haR, fun m hm => ?_⟩
  have hRatio : ‖a‖ / R ≤ 1 := (div_le_one hR₀).mpr haR.le
  have h := hLower.trans (pow_le_pow_of_le_one (div_nonneg ha₀.le hR₀.le) hRatio (hm.trans (Nat.le_succ n)))
  rw [div_pow, le_div_iff₀ (pow_pos hR₀ _)] at h
  simpa only [θ, div_eq_mul_inv, mul_comm] using h

end EValuesFactorization
