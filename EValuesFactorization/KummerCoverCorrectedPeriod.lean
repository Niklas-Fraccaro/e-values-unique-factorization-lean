import EValuesFactorization.KummerCoverRegularLift
import EValuesFactorization.CoverRegularPeriod

/-! A further Kummer refinement kills the regular central block multiplier. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial

local notation "k₀" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k₀

/-- After one more Kummer refinement, the regular multiplier satisfies
the full cyclic period relation over the original Laurent base. -/
theorem exists_kummerRegularMultiplier_periodic_lift [IsAlgClosed k₀]
    {Q H : Type} [CommRing Q] [CommRing H] [HopfAlgebra k₀ Q] [HopfAlgebra k₀ H]
    (j : Q →ₐc[k₀] H)
    (hFinite : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.Finite Q H)
    (hEtale : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Algebra.Etale Q H)
    (hFlat : letI : Algebra Q H := (j : Q →ₐ[k₀] H).toRingHom.toAlgebra; Module.FaithfullyFlat Q H)
    {θ₀ : Q →ₐc[k₀] Q} {θ : H →ₐc[k₀] H} (hθ : ∀ a, θ (j a) = j (θ₀ a))
    {q : ℕ} (hq : 0 < q) (ζ : k₀ˣ) (hζ : IsPrimitiveRoot ζ q)
    (hθOrder : ∀ a : H →ₐ[k₀] R, (hopfPointPrecompose θ)^[q] a = a)
    (σ : Q →ₐ[k₀] R) (hPeriod : coverRegularMultiplier (laurentScale ζ) θ₀ σ q = hopfPointOne) :
    ∃ (e : ℕ), 0 < e ∧ ∃ (ξ : k₀ˣ) (τ : H →ₐ[k₀] R),
      IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ ∧
      hopfPointPrecompose j τ = (kummerAlgHom k₀ e).comp σ ∧
      coverRegularMultiplier (laurentScale ξ) θ τ (q * e) = hopfPointOne := by
  obtain ⟨e, he, ξ, τ, z, hξ, hξζ, hτ, hz, hBlock⟩ :=
    exists_kummerRegularMultiplier_lift j hFinite hEtale hFlat hθ hq ζ hζ σ hPeriod
  letI : Group (H →ₐ[k₀] k₀) := hopfPointGroup
  letI : Group (H →ₐ[k₀] R) := hopfPointGroup
  obtain ⟨r, hr, hzOrder⟩ := exists_positive_coverKernelPoint_pow_eq_one j hEtale z hz
  obtain ⟨η, hη, hηξ⟩ := exists_compatible_kummerGenerator (Nat.mul_pos hq he) hr hξ
  let f := kummerAlgHom k₀ r
  let s := f.comp τ
  have hCoeff (a : R) : laurentScale η (f a) = f (laurentScale ξ a) :=
    DFunLike.congr_fun (kummerDeck_coordinate_commutes hηξ) a
  have hRefine (d : ℕ) (a : R) : ((laurentScale η) ^ d) (f a) =
      f (((laurentScale ξ) ^ d) a) := by
    induction d with
    | zero => rfl
    | succ d hd => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hd, hCoeff]
  have hFix : ((laurentScale η) ^ (q * e)).toAlgHom.comp s = s := by
    apply AlgHom.ext
    intro a
    change ((laurentScale η) ^ (q * e)) (f (τ a)) = f (τ a)
    rw [hRefine, laurentScale_pow_eq_one hξ.pow_eq_one]
    rfl
  have hΘ (n : ℕ) (a : H →ₐ[k₀] R) : (hopfPointPrecompose θ)^[(q * n)] a = a := by
    induction n with
    | zero => rfl
    | succ n hn => rw [Nat.mul_succ, Function.iterate_add_apply, hθOrder, hn]
  have hBlock' : coverRegularMultiplier (laurentScale η) θ s (q * e) =
      (Algebra.ofId k₀ R).comp z := by
    have hσ : hopfPointPrecompose (BialgHom.id k₀ H) s = f.comp τ :=
      AlgHom.ext fun _ => rfl
    have h := coverRegularMultiplier_precompose (BialgHom.id k₀ H) f hCoeff
      (θ₀ := θ) (θ := θ) (fun _ => rfl) hσ (q * e)
    change coverRegularMultiplier (laurentScale η) θ s (q * e) =
      f.comp (coverRegularMultiplier (laurentScale ξ) θ τ (q * e)) at h
    rw [h, hBlock, ← AlgHom.comp_assoc]
    exact congrArg (fun u : k₀ →ₐ[k₀] R => u.comp z) (Subsingleton.elim _ _)
  let g : (H →ₐ[k₀] k₀) →* (H →ₐ[k₀] R) :=
    { toFun := fun a => (Algebra.ofId k₀ R).comp a
      map_one' := hopfPointOne_postcompose _
      map_mul' := hopfPointMul_postcompose _ }
  have hKill : coverRegularMultiplier (laurentScale η) θ s ((q * e) * r) = hopfPointOne := by
    rw [coverRegularMultiplier_block_power (laurentScale η) θ s hFix (hΘ e) r, hBlock']
    change (g z) ^ r = g 1
    rw [← map_pow, hzOrder]
  have hLift : hopfPointPrecompose j s = (kummerAlgHom k₀ (e * r)).comp σ := by
    change f.comp (hopfPointPrecompose j τ) = _
    rw [hτ, ← AlgHom.comp_assoc, kummerAlgHom_comp]
  refine ⟨e * r, Nat.mul_pos he hr, η, s, ?_, ?_, hLift, ?_⟩
  · simpa only [Nat.mul_assoc] using hη
  · rw [mul_comm e r, pow_mul, hηξ, hξζ]
  · simpa only [Nat.mul_assoc] using hKill

end EValuesFactorization
