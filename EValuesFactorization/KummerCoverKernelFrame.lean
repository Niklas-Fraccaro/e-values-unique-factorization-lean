import EValuesFactorization.AbsoluteCoverKernelBranchFrame
import EValuesFactorization.KummerDifferentialProductTorsor
import EValuesFactorization.KummerProductFaithfulFlat
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.Ideal

/-! The lifted cyclic generator gives the absolute frame of the central product. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct Matrix EValuesFactorization

/-- The Laurent coefficient ring is a localization of the polynomial PID. -/
theorem laurentPolynomial_isPrincipalIdealRing (k : Type*) [Field k] :
    IsPrincipalIdealRing (LaurentPolynomial k) := by
  constructor
  intro I
  letI : Module (LaurentPolynomial k) (LaurentPolynomial k) := Semiring.toModule
  let f := algebraMap (Polynomial k) (LaurentPolynomial k)
  let J := I.comap f
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal J
  refine ⟨⟨f p, ?_⟩⟩
  change I = Ideal.span {f p}
  change J = Ideal.span {p} at hp
  have hI : Ideal.map f J = I :=
    IsLocalization.map_comap (Submonoid.powers (Polynomial.X : Polynomial k)) (LaurentPolynomial k) I
  rw [← hI, hp, Ideal.map_span, Set.image_singleton]

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Algebra k K] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q
local notation "A" => S ⊗[k] H
local notation "ρ" => productConstantCoaction k S H

private def kernelFrameLaurentRing : CommRing R := inferInstance
local instance (priority := 4500) : CommRing R := kernelFrameLaurentRing
local instance (priority := 4500) : CommSemiring R := kernelFrameLaurentRing.toCommSemiring
local instance (priority := 4500) : AddCommMonoid R := kernelFrameLaurentRing.toAddCommMonoid
local instance (priority := 4500) : Module R R := Semiring.toModule
local instance (priority := 4500) : Module k R := Algebra.toModule

local instance : IsScalarTower k R A :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change (algebraMap k S c) ⊗ₜ[k] (1 : H) =
      algebraMap R S (algebraMap k R c) ⊗ₜ[k] (1 : H)
    exact congrArg (· ⊗ₜ[k] (1 : H)) (IsScalarTower.algebraMap_apply k R S c)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The horizontal cyclic generator produces a single positive frame
with the connected and finite-kernel coactions. -/
theorem exists_kummerCoverKernelFrame_of_generator [Algebra.FiniteType k H]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (dR : Derivation k R R) (D : Derivation k A A)
    (hD : ∀ a, D (algebraMap R A a) = algebraMap R A (dR a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k A c = a)
    (E : A ≃ₐ[k] A)
    (hE : E (KummerExtension.power k q 1 ⊗ₜ[k] (1 : H)) =
      (algebraMap k S ζ * KummerExtension.power k q 1) ⊗ₜ[k] (1 : H))
    (hED : ∀ a, D (E a) = E (D a))
    (hρ : ∀ a, tensorDerivation D (ρ a) = ρ (D a))
    (γ : H →ₐ[k] K) (ρK : A →ₐ[k] A ⊗[k] K)
    (hρK : ∀ a, Algebra.TensorProduct.map (AlgHom.id k A) γ (ρ a) = ρK a) :
    ∃ (d : ℕ) (U : (Matrix (Fin (d + 1)) (Fin (d + 1)) H)ˣ)
      (Y : (Matrix (Fin (d + 1)) (Fin (d + 1)) A)ˣ) (C : Matrix (Fin (d + 1)) (Fin (d + 1)) R),
      Algebra.adjoin k (Set.range fun ij : Fin (d + 1) × Fin (d + 1) => U.val ij.1 ij.2) = ⊤ ∧
      matrixDerivative D Y.val = (algebraMap R A).mapMatrix C * Y.val ∧
      Y.val.map (ρ).toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom *
          U.val.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H).toRingHom ∧
      (Y.val.map ρK.toRingHom =
        Y.val.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] K).toRingHom *
          (U.val.map γ.toRingHom).map
            (Algebra.TensorProduct.includeRight : K →ₐ[k] A ⊗[k] K).toRingHom) ∧
      ∀ a, tensorDerivation D (ρK a) = ρK (D a) := by
  letI : IsPrincipalIdealRing R := laurentPolynomial_isPrincipalIdealRing k
  letI : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  letI : Nontrivial S := (KummerExtension.toLaurent k q).symm.injective.nontrivial
  letI : Nontrivial A := (Algebra.TensorProduct.includeLeft_injective
    («S» := k) («A» := S) (algebraMap k H).injective).nontrivial
  letI : Module.FaithfullyFlat R A := kummerProduct_faithfullyFlat hq H
  letI : Algebra.FiniteType k (Fin q → H) := finiteType_deckCoordinateProduct
  let τ (i : Fin q) := E ^ i.val
  obtain ⟨chart, hChart⟩ := exists_kummerTwistedProductSplitChart hq ζ hζ τ
    (kummerProductPowers_restrict hq ζ hζ E hE)
  have hIdentity (a : A) : τ ⟨0, hq⟩ a = a := by
    change (E ^ (0 : ℕ)) a = a
    simp
  exact exists_absoluteCoverKernelFrame_of_deckBranches (k := k) (B := R) («S» := A) (H := H) (K := K) (ι := Fin q)
    dR D hD hC (fun i => (τ i).toAlgHom)
    (fun i => derivation_commutes_kummerProductPowers D E hED i.val) ⟨0, hq⟩ hIdentity
    ρ hρ chart hChart γ ρK hρK

end EValuesFactorization
