import EValuesFactorization.ActualCyclicProductCore
import WideE.Pianzola

/-! The marked finite semidirect quotient over the Laurent line is the
product of its original Kummer component and its connected factor. -/

open scoped TensorProduct WideE

namespace EValuesFactorization

open WideE LaurentPolynomial

set_option synthInstance.maxHeartbeats 130000

local notation "κ" => WideE.AlgebraicComplex
local notation "R" => LaurentPolynomial κ

variable {S H D ι : Type} [CommRing S] [CommRing H] [CommRing D] [Fintype ι] [DecidableEq ι]
  [Algebra κ S] [Algebra R S] [IsScalarTower κ R S]
  [HopfAlgebra κ H] [HopfAlgebra κ D] [Algebra.Smooth κ D]
  [ConnectedSpace (PrimeSpectrum D)] [IsAlgClosed κ] {q : ℕ}

local notation "Q" => KummerExtension κ q

set_option maxHeartbeats 1300000 in
/-- The Kummer generator fixes the component map, and Pianzola's section
trivializes the connected residual torsor over that exact component.
The product uses the prescribed connected-group projection. -/
theorem exists_actualCyclicResidualProduct
    (T : AffineHopfTorsor κ R S H) (u : H ≃ₐ[κ] (ι → D))
    (ix : ι ≃ Fin q) (i : ι) (π : H →ₐc[κ] D) (hπ : ∀ a, π a = u a i)
    (f : Q →ₐ[R] S) (hf : Function.Injective f)
    (hq : 0 < q) (ζ : κ) (hζ : IsPrimitiveRoot ζ q)
    (hβ : letI := T.group_finiteType
      T.coaction (f (KummerExtension.power κ q 1)) =
        f (KummerExtension.power κ q 1) ⊗ₜ[κ]
          (productComponentHopfPresentation u).inclusion (fun j => ζ ^ (ix j).val)) :
    ∃ e : S ≃ₐ[κ] Q ⊗[κ] D,
      (∀ a, e (f a) = a ⊗ₜ[κ] (1 : D)) ∧
      ∀ a, productConstantCoaction κ Q D (e a) =
        Algebra.TensorProduct.map e.toAlgHom (π : H →ₐ[κ] D) (T.coaction a) :=
  exists_actualCyclicResidualProduct_of_pianzola pianzolaForKummerAlgebras T u ix i π hπ f hf hq ζ hζ hβ

end EValuesFactorization
