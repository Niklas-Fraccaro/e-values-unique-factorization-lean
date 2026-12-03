import EValuesFactorization.AlgebraicExtensionNorm
import EValuesFactorization.TameUnitRoots

/-! The completed algebraic closure, and the tame scalar roots needed for
the analytic comparison over an algebraically closed ground field. -/

noncomputable section

namespace EValuesFactorization.AlgebraicCompletion

open UniformSpace

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]

scoped instance closureNormedField : NontriviallyNormedField (AlgebraicClosure K) :=
  algebraicExtensionNormedField (K := K)

scoped instance closureUltrametric : IsUltrametricDist (AlgebraicClosure K) :=
  algebraicExtension_isUltrametricDist (K := K)

scoped instance closureNormedAlgebra : NormedAlgebra K (AlgebraicClosure K) :=
  algebraicExtensionNormedAlgebra (K := K)

/-- Completion of the algebraic closure with its extended ultrametric norm. -/
abbrev Coefficients (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] :=
  Completion (AlgebraicClosure K)

scoped instance coefficientsNormedField : NontriviallyNormedField (Coefficients K) := by
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm (AlgebraicClosure K)
  refine ⟨(a : Coefficients K), ?_, ?_⟩
  · intro h
    have h₀ : a = 0 := Completion.coe_injective (AlgebraicClosure K) (h.trans Completion.coe_zero.symm)
    exact (not_lt_of_ge zero_le_one) (by simpa only [h₀, norm_zero] using ha)
  · rw [Completion.norm_coe]
    exact ha.ne'

scoped instance coefficientsUltrametric : IsUltrametricDist (Coefficients K) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    simpa only [← Completion.coe_add, Completion.norm_coe] using IsUltrametricDist.norm_add_le_max a b

scoped instance coefficientsCharZero [CharZero K] : CharZero (Coefficients K) :=
  charZero_of_injective_algebraMap (algebraMap K (Coefficients K)).injective

/-- Scalars of an isometric subfield of the original field act normedly on
the completed algebraic closure. -/
def coefficientsNormedAlgebraOfTower (k : Type*) [NormedField k] [NormedAlgebra k K] :
    NormedAlgebra k (Coefficients K) where
  toAlgebra := ((algebraMap K (Coefficients K)).comp (algebraMap k K)).toAlgebra
  norm_smul_le x y := by
    change ‖algebraMap K (Coefficients K) (algebraMap k K x) * y‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul, norm_algebraMap', norm_algebraMap']

/-- An arbitrary algebraic ground extension embeds into the completed
algebraic closure, extending the given map of the smaller field to `K`. -/
def lift {F k : Type*} [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]
    (j : F →+* K) : k →+* Coefficients K := by
  letI : Algebra F (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp j).toAlgebra
  exact Completion.coeRingHom.comp (IsAlgClosed.lift : k →ₐ[F] AlgebraicClosure K).toRingHom

@[simp] theorem lift_algebraMap {F k : Type*} [Field F] [Field k] [Algebra F k]
    [Algebra.IsAlgebraic F k] (j : F →+* K) (a : F) :
    lift j (algebraMap F k a) = algebraMap K (Coefficients K) (j a) := by
  letI : Algebra F (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp j).toAlgebra
  change ((IsAlgClosed.lift : k →ₐ[F] AlgebraicClosure K) (algebraMap F k a) : Coefficients K) = _
  rw [AlgHom.commutes]
  rfl

/-- Tame constant roots in the completed algebraic closure follow from
roots in its dense algebraic subfield and a principal-unit correction. -/
theorem exists_pow_eq_of_tame {p m : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hm : 0 < m) (htame : ¬ p ∣ m) (c : Coefficients K) :
    ∃ b : Coefficients K, b ^ m = c := by
  letI : NormedAlgebra ℚ_[p] (Coefficients K) := coefficientsNormedAlgebraOfTower ℚ_[p]
  by_cases hc : c = 0
  · exact ⟨0, by rw [hc, zero_pow hm.ne']⟩
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp
    (Completion.denseRange_coe : DenseRange ((↑) : AlgebraicClosure K → Coefficients K))
    c (‖c‖ / 3) (by positivity)
  let a₁ : Coefficients K := a
  have haDist : ‖c - a₁‖ < ‖c‖ / 3 := by simpa only [dist_eq_norm] using ha
  have haBound : ‖c‖ ≤ ‖c - a₁‖ + ‖a₁‖ := by
    simpa only [sub_add_cancel] using norm_add_le (c - a₁) a₁
  have haPos : 0 < ‖a₁‖ := by
    have hcPos := norm_pos_iff.mpr hc
    linarith
  have haNe : a₁ ≠ 0 := norm_pos_iff.mp haPos
  have hClose : ‖c / a₁ - 1‖ < 1 := by
    rw [← div_self haNe, ← sub_div, norm_div, div_lt_one haPos]
    linarith
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  obtain ⟨q, _, hq, _⟩ := exists_principalUnit_root_of_padic htame hClose
  refine ⟨(b : Coefficients K) * q, ?_⟩
  have hb₁ : (b : Coefficients K) ^ m = a₁ := by
    change (Completion.coeRingHom b) ^ m = Completion.coeRingHom a
    rw [← map_pow, hb]
  rw [mul_pow, hb₁, hq, add_comm, sub_add_cancel, mul_div_cancel₀ _ haNe]

end EValuesFactorization.AlgebraicCompletion
