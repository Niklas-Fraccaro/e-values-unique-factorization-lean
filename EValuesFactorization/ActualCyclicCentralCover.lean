import EValuesFactorization.KummerCoverCorrectedAction
import EValuesFactorization.RegularCyclicTorsorChart
import EValuesFactorization.FiniteKernelLiftUniqueness

/-! The corrected central lift above the literal marked quotient chart. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open WideE LaurentPolynomial

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {S J H : Type} [CommRing S] [CommRing J] [CommRing H]
  [Algebra κ S] [HopfAlgebra κ J] [HopfAlgebra κ H]

/-- On an integral central cover, a lifted cyclic action inherits its order
from the prescribed action downstairs. -/
theorem coverGroupActionIterate_eq_id_of_finite_lift [IsAlgClosed κ] [IsDomain H]
    (j : J →ₐc[κ] H) [Module.Finite κ (H ⧸ hopfKernelIdeal j)]
    {θ₀ : J →ₐc[κ] J} {θ : H →ₐc[κ] H} (hθ : ∀ a, θ (j a) = j (θ₀ a))
    {q : ℕ} (hPeriod : coverGroupActionIterate θ₀ q = BialgHom.id κ J) :
    coverGroupActionIterate θ q = BialgHom.id κ H := by
  have hNat (n : ℕ) (a : J) :
      coverGroupActionIterate θ n (j a) = j (coverGroupActionIterate θ₀ n a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n hn =>
      change coverGroupActionIterate θ n (θ (j a)) = j (coverGroupActionIterate θ₀ n (θ₀ a))
      rw [hθ, hn]
  apply bialgHom_eq_of_comp_eq_of_finiteHopfKernel j
  apply BialgHom.ext
  intro a
  change coverGroupActionIterate θ q (j a) = j a
  simpa only [hPeriod, BialgHom.id_apply] using hNat q a

set_option maxHeartbeats 1300000 in
/-- The regular cyclic multiplier from the original marked quotient admits
the corrected central lift. The resulting deck square uses precisely the
prescribed central morphism and the original quotient chart. -/
theorem exists_actualCyclicCentralCover [IsAlgClosed κ] (j : J →ₐc[κ] H)
    (hFinite : letI : Algebra J H := (j : J →ₐ[κ] H).toRingHom.toAlgebra; Module.Finite J H)
    (hEtale : letI : Algebra J H := (j : J →ₐ[κ] H).toRingHom.toAlgebra; Algebra.Etale J H)
    (hFlat : letI : Algebra J H := (j : J →ₐ[κ] H).toRingHom.toAlgebra; Module.FaithfullyFlat J H)
    {θ₀ : J →ₐc[κ] J} {θ : H →ₐc[κ] H} (hθ : ∀ a, θ (j a) = j (θ₀ a))
    {q : ℕ} (hq : 0 < q) (ζ : κˣ) (hζ : IsPrimitiveRoot ζ q)
    (hθOrder : coverGroupActionIterate θ q = BialgHom.id κ H)
    (ρ₀ : S →ₐ[κ] S ⊗[κ] J)
    (p : S ≃ₐ[κ] R ⊗[κ] J)
    (hp : ∀ a, productConstantCoaction κ R J (p a) =
      Algebra.TensorProduct.map p.toAlgHom (AlgHom.id κ J) (ρ₀ a))
    (E₀ : S ≃ₐ[κ] S) (hOrder : E₀ ^ q = 1)
    (hCoordinate : E₀ (p.symm ((T 1 : R) ⊗ₜ[κ] (1 : J))) =
      p.symm (laurentScale ζ (T 1) ⊗ₜ[κ] (1 : J)))
    (hE : ∀ a, ρ₀ (E₀ a) =
      Algebra.TensorProduct.map E₀.toAlgHom (θ₀ : J →ₐ[κ] J) (ρ₀ a)) :
    ∃ (e : ℕ), 0 < e ∧
      ∃ (ξ : κˣ) (σ : J →ₐ[κ] R) (τ : H →ₐ[κ] R)
        (E : (R ⊗[κ] H) ≃ₐ[κ] R ⊗[κ] H),
        let F := (Algebra.TensorProduct.map (kummerAlgHom κ e) (j : J →ₐ[κ] H)).comp p.toAlgHom
        IsPrimitiveRoot ξ (q * e) ∧ ξ ^ e = ζ ∧
        hopfPointPrecompose j τ = (kummerAlgHom κ e).comp σ ∧
        E.toAlgHom = regularCoverCoordinateStep (laurentScale ξ) θ τ ∧
        E ^ (q * e) = 1 ∧
        ∀ a, E (F a) = F (E₀ a) := by
  let i : R →ₐ[κ] S := p.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
  have hBaseEq : E₀.toAlgHom.comp i = i.comp (laurentScale ζ).toAlgHom :=
    laurentAlgHom_ext hCoordinate
  have hBase (a : R) : E₀ (p.symm (a ⊗ₜ[κ] (1 : J))) =
      p.symm (laurentScale ζ a ⊗ₜ[κ] (1 : J)) :=
    DFunLike.congr_fun hBaseEq a
  obtain ⟨σ, hσ, hσOrder⟩ :=
    exists_regularCyclicTorsorChart ρ₀ p hp E₀ (laurentScale ζ) θ₀ hOrder hBase hE
  obtain ⟨e, he, ξ, τ, E, hξ, hξζ, hτ, hUpper, hUpperOrder, hDeck⟩ :=
    exists_kummerCentralCoverCoordinateAut j hFinite hEtale hFlat hθ hq ζ hζ hθOrder σ hσOrder
  refine ⟨e, he, ξ, σ, τ, E, hξ, hξζ, hτ, hUpper, hUpperOrder, ?_⟩
  intro a
  let F := Algebra.TensorProduct.map (kummerAlgHom κ e) (j : J →ₐ[κ] H)
  change E (F (p a)) = F (p (E₀ a))
  rw [hσ]
  exact DFunLike.congr_fun hDeck (p a)

end EValuesFactorization
