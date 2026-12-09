import EValuesFactorization.ReductiveUnipotentTensor
import EValuesFactorization.NumericalCharacterKernelHopfData

/-! Compatible reductive quotients and the polynomial unipotent factor
for the actual character-kernel tower. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance numericalReductiveExponentialAlgebra : Algebra k₀ B := exponentialAlgebra.algebra
local instance numericalReductiveGroundClosed : IsAlgClosed k₀ := stage17_algebraicTaylorField_isAlgClosed

section AbstractTower

variable {H : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, HopfAlgebra k₀ (H n)]
  (A : Type) [CommRing A] [Algebra B A] (ev : ∀ n, H n →ₐ[k₀] ℂ)
  (hev : ∀ n, Injective (ev n))
  (classify : ∀ n (u : (H n)ˣ), IsAlgebraicScalarExp (ev n (u : H n)))

local notation "b" => (fun n => numericalCharacterGroupBialgHom (ev n) (classify n) (hev n))
local notation "K" => (fun n => H n ⧸ hopfKernelIdeal (b n))

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 2000000 in
/-- The reductive and polynomial factors come from the same character kernels
and retain their comparison with every transition respecting the numerical evaluation. -/
def HasNumericalCharacterReductivePolynomialTower (n₀ : ℕ) : Prop :=
  letI : ∀ n, HopfAlgebra k₀ (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  ∃ (C : Type) (ring : CommRing C),
    letI : CommRing C := ring
    ∃ (hopf : HopfAlgebra k₀ C),
      letI : HopfAlgebra k₀ C := hopf
      ∃ (e : ∀ n, K n →ₐc[k₀] C) (g : ∀ n, K n →ₐc[k₀] K (n + 1))
        (Q : ∀ n, UnitriangularKernelQuotient k₀ (K n)),
        IsDomain C ∧ (∀ n, Injective (e n)) ∧ (∀ x : C, ∃ n y, e n y = x) ∧
        (∀ n, (e (n + 1)).comp (g n) = e n) ∧
        (∀ n, (Q n).HasReductiveMatrixData) ∧
        (∀ n, (Q n).HasDominantKernelTransition (Q (n + 1)) (g n)) ∧
        (∀ n m (v : H n →ₐc[k₀] H m) (hv : (ev m).comp (v : H n →ₐ[k₀] H m) = ev n),
          (e m).comp (numericalCharacterKernelTransition (ev n) (ev m) (hev n) (hev m)
            (classify n) (classify m) v hv) = e n) ∧
        Nonempty ((B ⊗[k₀] C) ≃ₐ[B] A) ∧
        letI : ∀ n, HopfAlgebra k₀ (Q n).base := fun n => (Q n).isHopf.hopfAlgebra
        let R := ⨆ n, ((e n : K n →ₐ[k₀] C).comp
          ((Q n).projection : (Q n).base →ₐ[k₀] K n)).range
        ∃ (d : ℕ) (J : Type) (E : (R ⊗[k₀] MvPolynomial (Fin d ⊕ J) k₀) ≃ₐ[k₀] C),
          (∀ a : R, E (a ⊗ₜ[k₀] (1 : MvPolynomial (Fin d ⊕ J) k₀)) = (a : C)) ∧
          ∀ a : Fin d, E ((1 : R) ⊗ₜ[k₀] MvPolynomial.X (.inl a)) ∈ (e n₀ : K n₀ →ₐ[k₀] C).range

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 2200000 in
/-- Choose compatible reductive quotients on the literal finite character
kernels, and assemble their unipotent kernels into the polynomial factor. -/
theorem HasNumericalCharacterKernelHopfTower.reductivePolynomialTower
    [∀ n, Algebra.FiniteType k₀ (H n)] (n₀ : ℕ)
    {j : ∀ n, H n → A} (h : HasNumericalCharacterKernelHopfTower A j ev hev classify) :
    HasNumericalCharacterReductivePolynomialTower A ev hev classify n₀ := by
  letI : ∀ n, HopfAlgebra k₀ (K n) := fun n => (hopfKernelIdeal_isHopf (b n)).quotientHopf
  obtain ⟨C, ring, hopf, e, g, hDom, hInj, hCofinal, hComp, hMark, E, _⟩ := h
  letI : CommRing C := ring
  letI : HopfAlgebra k₀ C := hopf
  letI : IsDomain C := hDom
  letI (n : ℕ) : IsDomain (K n) := Function.Injective.isDomain (e n : K n →ₐ[k₀] C) (hInj n)
  letI (n : ℕ) : Algebra.FiniteType k₀ (K n) :=
    Algebra.FiniteType.of_surjective inferInstance (Ideal.Quotient.mkₐ k₀ (hopfKernelIdeal (b n)))
      (Ideal.Quotient.mkₐ_surjective k₀ (hopfKernelIdeal (b n)))
  have hg (n : ℕ) : Injective (g n) := by
    have h : Injective ((e (n + 1)).comp (g n)) := (hComp n).symm ▸ hInj n
    exact Injective.of_comp h
  obtain ⟨Q, hQ, hTransition⟩ := UnitriangularKernelQuotient.exists_dominant_reductive_tower K g hg
  have hAlgComp (n : ℕ) :
      (e (n + 1) : K (n + 1) →ₐ[k₀] C).comp (g n : K n →ₐ[k₀] K (n + 1)) =
        (e n : K n →ₐ[k₀] C) :=
    congrArg (fun f : K n →ₐc[k₀] C => (f : K n →ₐ[k₀] C)) (hComp n)
  exact ⟨C, ring, hopf, e, g, Q, hDom, hInj, hCofinal, hComp, hQ, hTransition, hMark, ⟨E⟩,
    UnitriangularKernelQuotient.exists_polynomialTensor_of_dominant_reductive_tower
      g (fun n => (e n : K n →ₐ[k₀] C)) hInj hCofinal hAlgComp Q hTransition n₀⟩

end AbstractTower

end

end EValuesFactorization
