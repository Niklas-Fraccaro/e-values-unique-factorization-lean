import EValuesFactorization.CentralKummerProduct
import EValuesFactorization.DifferentialCover
import EValuesFactorization.CoverRealization
import EValuesFactorization.LaurentSplitBaseChange
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! The finite étale central Kummer product inherits the differential structure. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial k₀

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 160000

universe u

private theorem exists_derivation_lift_compatible_of_etale
    {k : Type*} {T S : Type u} [CommRing k] [CommRing T] [CommRing S]
    [Algebra k T] [Algebra k S] [Algebra T S] [IsScalarTower k T S]
    [Algebra.Etale T S]
    (δ : Derivation k T T) (ψ₀ : T →ₐ[k] T) (ψ : S →ₐ[k] S)
    (hδ : ∀ a, δ (ψ₀ a) = ψ₀ (δ a))
    (hStep : ∀ a, ψ (algebraMap T S a) = algebraMap T S (ψ₀ a)) :
    ∃! D : Derivation k S S,
      (∀ a, D (algebraMap T S a) = algebraMap T S (δ a)) ∧ ∀ b, D (ψ b) = ψ (D b) := by
  obtain ⟨D, hD, hUnique⟩ := existsUnique_derivationOverConstants_of_formallyEtale (S := S) δ
  have hLift : ∀ b, D (ψ b) = ψ (D b) := by
    apply differential_compatibility_of_unramified («R» := T) ψ.toRingHom D D
    intro a
    change D (ψ (algebraMap T S a)) = ψ (D (algebraMap T S a))
    rw [hStep, hD, hδ, hD, hStep]
  exact ⟨D, ⟨hD, hLift⟩, fun D' hD' => hUnique D' hD'.1⟩

/-- The extended derivation on the actual finite étale product is
compatible with every regular cyclic step lifting a downstairs
differential step. -/
theorem exists_centralKummerProduct_derivation
    {Q H : Type} [CommRing Q] [CommRing H] [Algebra k₀ Q] [Algebra k₀ H]
    [Algebra Q H] [IsScalarTower k₀ Q H] [Module.Finite Q H] [Algebra.Etale Q H]
    (q e : ℕ) (he : 0 < e)
    (δ : Derivation k₀ (R ⊗[k₀] Q) (R ⊗[k₀] Q))
    (ψ₀ : R ⊗[k₀] Q →ₐ[k₀] R ⊗[k₀] Q) (ψ : R ⊗[k₀] H →ₐ[k₀] R ⊗[k₀] H)
    (hδ : ∀ a, δ (ψ₀ a) = ψ₀ (δ a)) :
    let f := Algebra.TensorProduct.map (kummerAlgHom k₀ e) (IsScalarTower.toAlgHom k₀ Q H)
    ψ.comp f = f.comp ψ₀ →
    ∃! D : Derivation k₀ (R ⊗[k₀] H) (R ⊗[k₀] H),
      (∀ a, D (f a) = f (δ a)) ∧ ∀ b, D (ψ b) = ψ (D b) := by
  let T := R ⊗[k₀] Q
  let S := R ⊗[k₀] H
  let f := Algebra.TensorProduct.map (kummerAlgHom k₀ e) (IsScalarTower.toAlgHom k₀ Q H)
  dsimp only
  intro hStep
  change ψ.comp f = f.comp ψ₀ at hStep
  letI : Algebra T S := f.toAlgebra
  letI : IsScalarTower k₀ T S := IsScalarTower.of_algHom f
  have hEtale : Algebra.Etale T S :=
    (centralKummerProduct_finiteEtale (A := Q) (B := H) q e he).2
  letI : Algebra.Etale T S := hEtale
  have hStep' (a : T) : ψ (f a) = f (ψ₀ a) := AlgHom.congr_fun hStep a
  exact exists_derivation_lift_compatible_of_etale (k := k₀) (T := T) (S := S) δ ψ₀ ψ hδ hStep'

/-- The Kummer product with an integral coordinate ring is integral. -/
theorem centralKummerProduct_isDomain
    {k : Type*} [CommRing k] (H : Type*) [CommRing H] [Algebra k H] [IsDomain H] :
    IsDomain (LaurentPolynomial k ⊗[k] H) := by
  let e : (LaurentPolynomial k ⊗[k] H) ≃ₐ[k] LaurentPolynomial H :=
    (Algebra.TensorProduct.comm k (LaurentPolynomial k) H).trans
      ((addMonoidAlgebraBaseChangeEquiv k H ℤ).restrictScalars k)
  exact Function.Injective.isDomain e.toRingHom e.injective

private theorem differential_simple_of_derivation_lift
    {k T S : Type*} [CommRing k] [CommRing T] [Nontrivial T] [CommRing S] [IsDomain S]
    [Algebra k T] [Algebra k S] [Algebra T S] [Algebra.IsIntegral T S]
    (δ : Derivation k T T) (D : Derivation k S S)
    (hSimple : ∀ I : Ideal T, (∀ a ∈ I, δ a ∈ I) → I ≠ ⊥ → I = ⊤)
    (hD : ∀ a, D (algebraMap T S a) = algebraMap T S (δ a)) :
    ∀ I : Ideal S, (∀ a ∈ I, D a ∈ I) → I ≠ ⊥ → I = ⊤ := by
  letI : Differential T := ⟨δ.restrictScalars ℤ⟩
  letI : Differential S := ⟨D.restrictScalars ℤ⟩
  letI : DifferentialAlgebra T S := ⟨hD⟩
  exact eq_top_of_differentialIdeal_of_integral hSimple

set_option maxHeartbeats 2400000 in
/-- Differential simplicity of the lower product ascends to the integral
étale central lift by contraction of differential ideals. -/
theorem centralKummerProduct_differential_simple
    {Q H : Type} [CommRing Q] [CommRing H] [Algebra k₀ Q] [Algebra k₀ H] [IsDomain Q] [IsDomain H]
    [Algebra Q H] [IsScalarTower k₀ Q H] [Module.Finite Q H] [Algebra.Etale Q H]
    (q e : ℕ) (he : 0 < e)
    (δ : Derivation k₀ (R ⊗[k₀] Q) (R ⊗[k₀] Q)) (D : Derivation k₀ (R ⊗[k₀] H) (R ⊗[k₀] H))
    (hSimple : ∀ I : Ideal (R ⊗[k₀] Q), (∀ a ∈ I, δ a ∈ I) → I ≠ ⊥ → I = ⊤) :
    let f := Algebra.TensorProduct.map (kummerAlgHom k₀ e) (IsScalarTower.toAlgHom k₀ Q H)
    (∀ a, D (f a) = f (δ a)) →
    ∀ I : Ideal (R ⊗[k₀] H), (∀ a ∈ I, D a ∈ I) → I ≠ ⊥ → I = ⊤ := by
  let T := R ⊗[k₀] Q
  let S := R ⊗[k₀] H
  let f := Algebra.TensorProduct.map (kummerAlgHom k₀ e) (IsScalarTower.toAlgHom k₀ Q H)
  dsimp only
  intro hD
  letI : IsDomain T := centralKummerProduct_isDomain (k := k₀) Q
  letI : IsDomain S := centralKummerProduct_isDomain (k := k₀) H
  letI : Algebra T S := f.toAlgebra
  letI : Module.Finite T S := (centralKummerProduct_finiteEtale (A := Q) (B := H) q e he).1
  letI : Algebra.IsIntegral T S := Algebra.IsIntegral.of_finite T S
  exact differential_simple_of_derivation_lift (k := k₀) (T := T) (S := S) δ D hSimple hD

end EValuesFactorization
