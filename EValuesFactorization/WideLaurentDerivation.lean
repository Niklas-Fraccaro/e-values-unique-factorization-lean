import EValuesFactorization.WideLaurentTaylor

/-! The analytic Euler derivation is transported to the formal Laurent–log
field after ramification. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit

local notation "k₀" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "z₀" => restrictWide isWideEFunction_coordinate

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1050000

/-- The ordinary Euler derivation on the genuine Laurent E-function algebra. -/
def wideEulerDerivation : Derivation WideE.AlgebraicComplex WidePunctured WidePunctured :=
  z₀ • widePuncturedDerivation

@[simp] theorem wideEulerDerivation_apply (u : WidePunctured) :
    wideEulerDerivation u = z₀ * widePuncturedDerivation u := rfl

private theorem wideRamifiedTaylor_euler_of_entire (q : ℕ) (hq : q ≠ 0)
    {f : ℂ → ℂ} (hf : IsWideEFunction f) :
    formalAmbientDerivation q hq (wideRamifiedTaylor q hq (restrictWide hf)) =
      wideRamifiedTaylor q hq (wideEulerDerivation (restrictWide hf)) := by
  simp only [wideEulerDerivation_apply, widePuncturedDerivation_restrict, map_mul,
    wideRamifiedTaylor_restrictWide]
  rw [← map_mul]
  exact stage17_entireFormal_powerPullback_derivation k₀ q hq _

/-- The formal derivation agrees with the analytic derivation on every
punctured E-function, including functions with a pole at zero. -/
theorem wideRamifiedTaylor_euler (q : ℕ) (hq : q ≠ 0) (u : WidePunctured) :
    formalAmbientDerivation q hq (wideRamifiedTaylor q hq u) =
      wideRamifiedTaylor q hq (wideEulerDerivation u) := by
  let e := wideRamifiedTaylor q hq
  let Δ := formalAmbientDerivation (k := k₀) q hq
  let δ := wideEulerDerivation
  obtain ⟨f, hf, n, hu⟩ := u.property
  have huf : u * z₀ ^ n = restrictWide hf := by
    apply Subtype.ext
    funext z
    change u.val z * (z : ℂ) ^ n = f z
    rw [hu z, div_mul_cancel₀ _ (pow_ne_zero _ z.ne_zero)]
  have he (n : ℕ) : Δ (e (z₀ ^ n)) = e (δ (z₀ ^ n)) := by
    simp only [map_pow, Derivation.leibniz_pow, smul_eq_mul, map_nsmul, map_mul]
    rw [wideRamifiedTaylor_euler_of_entire q hq isWideEFunction_coordinate]
  have hunit : IsUnit (z₀ : WidePunctured) := by
    rw [← puncturedLaurentEmbedding_coordinate]
    exact (LaurentPolynomial.isUnit_T 1).map puncturedLaurentEmbedding.toRingHom
  have hnz : e (z₀ ^ n) ≠ 0 := ((hunit.pow n).map e).ne_zero
  change Δ (e u) = e (δ u)
  apply mul_right_cancel₀ hnz
  have hs : Δ (e u) * e (z₀ ^ n) + e u * Δ (e (z₀ ^ n)) =
      e (δ u) * e (z₀ ^ n) + e u * e (δ (z₀ ^ n)) := by
    calc
      Δ (e u) * e (z₀ ^ n) + e u * Δ (e (z₀ ^ n)) = Δ (e (u * z₀ ^ n)) := by
        rw [map_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      _ = e (δ (u * z₀ ^ n)) := by
        rw [huf]
        exact wideRamifiedTaylor_euler_of_entire q hq hf
      _ = e (δ u) * e (z₀ ^ n) + e u * e (δ (z₀ ^ n)) := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
        ring
  rw [he n] at hs
  exact add_right_cancel hs

end

end EValuesFactorization
