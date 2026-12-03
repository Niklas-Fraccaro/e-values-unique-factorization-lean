import EValuesFactorization.CoverRegularMultiplier
import EValuesFactorization.KummerDeck

/-! The regular cyclic multiplier lifts after finite Kummer refinement. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial

universe u

private theorem coverRegularMultiplier_period_mul
    {k H A : Type u} [Field k] [CommRing H] [CommRing A] [Algebra k A] [HopfAlgebra k H]
    (ρ : A ≃ₐ[k] A) (θ : H →ₐc[k] H) (σ : H →ₐ[k] A) (q : ℕ)
    (hρ : ρ ^ q = 1) (hPeriod : coverRegularMultiplier ρ θ σ q = hopfPointOne) (e : ℕ) :
    coverRegularMultiplier ρ θ σ (q * e) = (hopfPointOne : H →ₐ[k] A) := by
  have hStep (n : ℕ) : coverRegularMultiplier ρ θ σ (q + n) =
      coverRegularMultiplier ρ θ σ n := by
    induction n with
    | zero => exact hPeriod
    | succ n hn =>
        rw [Nat.add_succ, coverRegularMultiplier, coverRegularMultiplier, hn, pow_add, hρ, one_mul]
  induction e with
  | zero => rfl
  | succ e he =>
      rw [Nat.mul_succ, Nat.add_comm (q * e) q, hStep, he]

/-- Scaling by a root of unity has the corresponding finite period on the
Laurent coordinate algebra. -/
theorem laurentScale_pow_eq_one
    {k : Type*} [Field k] {q : ℕ} {ζ : kˣ} (hζ : ζ ^ q = 1) :
    (laurentScale ζ) ^ q = 1 := by
  have hT : laurentScale ζ (T 1) = C (ζ : k) * T 1 := by
    simpa only [Nat.cast_one, pow_one] using laurentScale_T_nat ζ 1
  have h (n : ℕ) : ((laurentScale ζ) ^ n) (T 1) = C ((ζ : k) ^ n) * T 1 := by
    induction n with
    | zero => simp [AlgEquiv.one_apply]
    | succ n hn =>
      rw [pow_succ', AlgEquiv.mul_apply, hn, map_mul, laurentScale_C, hT, ← mul_assoc,
        ← (C : k →+* LaurentPolynomial k).map_mul, ← pow_succ]
  have hEq : (((laurentScale ζ) ^ q).toAlgHom : LaurentPolynomial k →ₐ[k] LaurentPolynomial k) =
      AlgHom.id k (LaurentPolynomial k) := by
    apply laurentAlgHom_ext
    change ((laurentScale ζ) ^ q) (T 1) = T 1
    rw [h, show (ζ : k) ^ q = 1 from congrArg Units.val hζ, map_one, one_mul]
  exact AlgEquiv.ext fun a => DFunLike.congr_fun hEq a

local notation "k₀" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k₀

/-- Pull back a regular multiplier through the semisimple cover after a
positive Kummer refinement. A whole downstairs period becomes a single
constant kernel point upstairs. -/
theorem exists_kummerRegularMultiplier_lift [IsAlgClosed k₀]
    {Q H : Type} [CommRing Q] [CommRing H] [HopfAlgebra k₀ Q] [HopfAlgebra k₀ H]
    (j : Q →ₐc[k₀] H)
    (hFinite : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.Finite Q H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    (hFlat : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.FaithfullyFlat Q H)
    {θ₀ : Q →ₐc[k₀] Q} {θ : H →ₐc[k₀] H} (hθ : ∀ a, θ (j a) = j (θ₀ a))
    {q : ℕ} (hq : 0 < q) (ζ : k₀ˣ) (hζ : IsPrimitiveRoot ζ q)
    (σ : Q →ₐ[k₀] R) (hPeriod : coverRegularMultiplier (laurentScale ζ) θ₀ σ q = hopfPointOne) :
    ∃ (e : ℕ), 0 < e ∧ ∃ (ξ : k₀ˣ) (τ : H →ₐ[k₀] R) (z : H →ₐ[k₀] k₀),
      IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ ∧
      hopfPointPrecompose j τ = (kummerAlgHom k₀ e).comp σ ∧
      hopfPointPrecompose j z = hopfPointOne ∧
      coverRegularMultiplier (laurentScale ξ) θ τ (q * e) = (Algebra.ofId k₀ R).comp z := by
  let j₀ : Q →ₐ[k₀] H := j
  letI : Algebra Q H := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k₀ Q H := IsScalarTower.of_algHom j₀
  letI : Module.Finite Q H := hFinite
  letI : Algebra.Etale Q H := hEtale
  letI : Module.FaithfullyFlat Q H := hFlat
  obtain ⟨e, he, τ, hτ⟩ := exists_kummerMultiplierLift (B := H) σ
  obtain ⟨ξ, hξ, hξζ⟩ := exists_compatible_kummerGenerator hq he hζ
  have hτ' : hopfPointPrecompose j τ = (kummerAlgHom k₀ e).comp σ := hτ
  have hρ (a : R) : laurentScale ξ (kummerAlgHom k₀ e a) =
      kummerAlgHom k₀ e (laurentScale ζ a) := DFunLike.congr_fun (kummerDeck_coordinate_commutes hξζ) a
  have hDown := coverRegularMultiplier_period_mul (laurentScale ζ) θ₀ σ q
    (laurentScale_pow_eq_one hζ.pow_eq_one) hPeriod e
  obtain ⟨z, hz, hBlock⟩ := exists_constant_coverRegularMultiplier j (kummerAlgHom k₀ e)
    hEtale hρ hθ hτ' (q * e) hDown
  exact ⟨e, he, ξ, τ, z, hξ, hξζ, hτ', hz, hBlock⟩

end EValuesFactorization
