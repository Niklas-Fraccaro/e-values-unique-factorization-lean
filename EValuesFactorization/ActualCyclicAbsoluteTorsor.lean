import EValuesFactorization.AbsoluteCoverBranchMap
import EValuesFactorization.KummerDifferentialProductTorsor
import EValuesFactorization.KummerProductFaithfulFlat

/-! The corrected deck generator makes the actual upper absolute torsor. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct EValuesFactorization

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {N : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => KummerExtension k N
local notation "S" => Q ⊗[k] H
local notation "ρ" => productConstantCoaction k Q H

private def actualCyclicAbsoluteLaurentRing : CommRing R := inferInstance
local instance (priority := 4500) actualCyclicAbsoluteLaurentCommRing : CommRing R := actualCyclicAbsoluteLaurentRing
local instance (priority := 4500) actualCyclicAbsoluteLaurentCommSemiring : CommSemiring R :=
  actualCyclicAbsoluteLaurentRing.toCommSemiring
local instance (priority := 4500) actualCyclicAbsoluteLaurentAddMonoid : AddCommMonoid R :=
  actualCyclicAbsoluteLaurentRing.toAddCommMonoid
local instance (priority := 4500) actualCyclicAbsoluteLaurentSelfModule : Module R R := Semiring.toModule
local instance (priority := 4500) actualCyclicAbsoluteLaurentGroundModule : Module k R := Algebra.toModule

local instance actualCyclicAbsoluteGroundTower : IsScalarTower k R S :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change (algebraMap k Q c) ⊗ₜ[k] (1 : H) =
      algebraMap R Q (algebraMap k R c) ⊗ₜ[k] (1 : H)
    exact congrArg (· ⊗ₜ[k] (1 : H)) (IsScalarTower.algebraMap_apply k R Q c)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The corrected generator produces the absolute torsor on precisely the
upper product ring, and its identity branch restricts to the prescribed
connected cover coaction. -/
theorem exists_actualCyclicAbsoluteTorsor_of_generator
    (hN : 0 < N) (ξ : k) (hξ : IsPrimitiveRoot ξ N)
    (dR : Derivation k R R) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap R S a) = algebraMap R S (dR a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a)
    (E : S ≃ₐ[k] S)
    (hE : E (KummerExtension.power k N 1 ⊗ₜ[k] (1 : H)) =
      (algebraMap k Q ξ * KummerExtension.power k N 1) ⊗ₜ[k] (1 : H))
    (hED : ∀ a, D (E a) = E (D a))
    (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a)) :
    ∃ (G : Type u) (I : CommRing G), letI := I
      ∃ J : HopfAlgebra k G, letI := J
        ∃ (U : AffineHopfTorsor k R S G) (s : G →ₐ[k] H), Function.Surjective s ∧
          (∀ a, tensorDerivation D (U.coaction a) = U.coaction (D a)) ∧
          ∀ a, Algebra.TensorProduct.map (AlgHom.id k S) s (U.coaction a) = ρ a := by
  letI : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  letI : Nontrivial Q := (KummerExtension.toLaurent k N).symm.injective.nontrivial
  letI : Nontrivial S :=
    (Algebra.TensorProduct.includeLeft_injective («S» := k) (A := Q) (algebraMap k H).injective).nontrivial
  letI : Module.FaithfullyFlat R S := kummerProduct_faithfullyFlat hN H
  letI : Algebra.FiniteType k (Fin N → H) := finiteType_deckCoordinateProduct
  let τ (i : Fin N) := E ^ i.val
  obtain ⟨chart, hChart⟩ := exists_kummerTwistedProductSplitChart hN ξ hξ τ
    (kummerProductPowers_restrict hN ξ hξ E hE)
  obtain ⟨m, U, hU, hBranch⟩ := exists_absoluteCoverBranchMap (k := k) (B := R) («S» := S)
    (H := H) (ι := Fin N) dR D hD hC (fun i => (τ i).toAlgHom)
    (fun i => derivation_commutes_kummerProductPowers D E hED i.val) ρ hρ chart hChart
  obtain ⟨s, hs, hBranch₀⟩ := hBranch ⟨0, hN⟩
  let G := pvConstantAlgebra dR D hD
  let J := pvConstantHopfAlgebra dR D hD m hC
  refine ⟨G, inferInstance, J, U, s, hs, hU, fun a => ?_⟩
  rw [hBranch₀]
  change ρ ((E ^ (0 : ℕ)) a) = ρ a
  rw [pow_zero] <;> rfl

end EValuesFactorization
