import EValuesFactorization.KummerCoverCorrectedPeriod
import EValuesFactorization.CoverRegularActionNatural

/-! The corrected central Kummer lift carries the regular cyclic coordinate action. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k₀

universe u

private theorem coverGroupActionIterate_add
    {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (θ : H →ₐc[k] H) (n m : ℕ) :
    coverGroupActionIterate θ (n + m) = (coverGroupActionIterate θ n).comp (coverGroupActionIterate θ m) := by
  induction m with
  | zero => rfl
  | succ m hm =>
      rw [Nat.add_succ, coverGroupActionIterate, hm, coverGroupActionIterate] <;> rfl

private theorem precompose_coverGroupActionIterate
    {k H B : Type} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
    (θ : H →ₐc[k] H) (n : ℕ) (p : H →ₐ[k] B) :
    (hopfPointPrecompose θ)^[n] p = hopfPointPrecompose (coverGroupActionIterate θ n) p := by
  induction n with
  | zero => rfl
  | succ n hn => rw [Function.iterate_succ_apply', hn]; rfl

/-- Starting with the finite étale central morphism and the regular
downstairs cyclic step, the refined product admits a regular automorphism
lifting the cyclic generator with the required finite period. -/
theorem exists_kummerCentralCoverCoordinateAut [IsAlgClosed k₀]
    {Q H : Type} [CommRing Q] [CommRing H] [HopfAlgebra k₀ Q] [HopfAlgebra k₀ H]
    (j : Q →ₐc[k₀] H)
    (hFinite : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.Finite Q H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    (hFlat : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.FaithfullyFlat Q H)
    {θ₀ : Q →ₐc[k₀] Q} {θ : H →ₐc[k₀] H} (hθ : ∀ a, θ (j a) = j (θ₀ a))
    {q : ℕ} (hq : 0 < q) (ζ : k₀ˣ) (hζ : IsPrimitiveRoot ζ q)
    (hθOrder : coverGroupActionIterate θ q = BialgHom.id k₀ H)
    (σ : Q →ₐ[k₀] R) (hPeriod : coverRegularMultiplier (laurentScale ζ) θ₀ σ q = hopfPointOne) :
    ∃ (e : ℕ), 0 < e ∧ ∃ (ξ : k₀ˣ) (τ : H →ₐ[k₀] R) (E : (R ⊗[k₀] H) ≃ₐ[k₀] (R ⊗[k₀] H)),
      IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ ∧
      hopfPointPrecompose j τ = (kummerAlgHom k₀ e).comp σ ∧
      E.toAlgHom = regularCoverCoordinateStep (laurentScale ξ) θ τ ∧ E ^ (q * e) = 1 ∧
      E.toAlgHom.comp (Algebra.TensorProduct.map (kummerAlgHom k₀ e) (j : Q →ₐ[k₀] H)) =
        (Algebra.TensorProduct.map (kummerAlgHom k₀ e) (j : Q →ₐ[k₀] H)).comp
          (regularCoverCoordinateStep (laurentScale ζ) θ₀ σ) := by
  have hθPoint (p : H →ₐ[k₀] R) : (hopfPointPrecompose θ)^[q] p = p := by
    rw [precompose_coverGroupActionIterate, hθOrder] <;> rfl
  obtain ⟨e, he, ξ, τ, hξ, hξζ, hτ, hσ⟩ :=
    exists_kummerRegularMultiplier_periodic_lift j hFinite hEtale hFlat hθ hq ζ hζ hθPoint σ hPeriod
  have hOrder (m : ℕ) : coverGroupActionIterate θ (q * m) = BialgHom.id k₀ H := by
    induction m with
    | zero => rfl
    | succ m hm =>
        rw [Nat.mul_succ, coverGroupActionIterate_add, hm, hθOrder] <;> rfl
  obtain ⟨E, hE, hEOrder⟩ := exists_regularCoverCoordinateAut (laurentScale ξ) θ τ (Nat.mul_pos hq he)
    (laurentScale_pow_eq_one hξ.pow_eq_one) (hOrder e) hσ
  have hρ (a : R) : laurentScale ξ (kummerAlgHom k₀ e a) =
      kummerAlgHom k₀ e (laurentScale ζ a) := DFunLike.congr_fun (kummerDeck_coordinate_commutes hξζ) a
  refine ⟨e, he, ξ, τ, E, hξ, hξζ, hτ, hE, hEOrder, ?_⟩
  rw [hE]
  exact regularCoverCoordinateStep_natural j (kummerAlgHom k₀ e) hρ hθ hτ

end EValuesFactorization
