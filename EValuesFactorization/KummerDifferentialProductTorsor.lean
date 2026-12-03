import EValuesFactorization.KummerProductSplitChart
import EValuesFactorization.KummerDeckEquiv
import EValuesFactorization.KummerProductDeckPowers
import EValuesFactorization.ConnectedProductChart
import EValuesFactorization.DifferentialDeckBranches
import FormalAmbientDifferentialField

/-! The deck action of the finite central product gives its differential torsor. -/

noncomputable section

namespace EValuesFactorization

open WideE StrictEUnit LaurentPolynomial
open scoped TensorProduct EValuesFactorization

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

/-- A PV Hopf torsor on a differential algebra with exact constants. -/
def HasAffineDifferentialTorsor {k B S : Type*} [Field k] [CommRing B] [CommRing S] [Nontrivial S]
    [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S]
    (dB : Derivation k B B) (D : Derivation k S S)
    (hD : ∀ a, D (algebraMap B S a) = algebraMap B S (dB a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k S c = a) : Prop :=
  ∃ m : Function.Bijective (pvConstantMultiplication dB D hD),
    letI := pvConstantHopfAlgebra dB D hD m hC
    ∃ X : AffineHopfTorsor k B S (pvConstantAlgebra dB D hD),
      ∀ s, tensorDerivation D (X.coaction s) = X.coaction (D s)

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "S" => KummerExtension k q
local notation "A" => S ⊗[k] H

local instance : IsScalarTower k (LaurentPolynomial k) (KummerExtension k q ⊗[k] H) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change (algebraMap k S c) ⊗ₜ[k] (1 : H) =
      algebraMap R S (algebraMap k R c) ⊗ₜ[k] (1 : H)
    exact congrArg (· ⊗ₜ[k] (1 : H)) (IsScalarTower.algebraMap_apply k R S c)

/-- An injective horizontal formal point gives exact constants on the
product, because its formal ambient field has exact constants. -/
theorem exactCoverConstants_of_formalPoint {V : Type*} [CommRing V] [Algebra k V] [CharZero k]
    (n : ℕ) (hn : n ≠ 0) (D : Derivation k V V)
    (p : V →ₐ[k] RatFunc (LaurentSeries k)) (hp : Function.Injective p)
    (hD : ∀ a, formalAmbientDerivation n hn (p a) = p (D a)) :
    ∀ a, D a = 0 → ∃ c : k, algebraMap k V c = a := by
  intro a ha
  obtain ⟨c, hc⟩ := (formalAmbientDerivation_constants n hn (p a)).mp (by rw [hD, ha, map_zero])
  exact ⟨c, hp ((p.commutes c).trans hc)⟩

set_option maxHeartbeats 2400000 in
/-- A lift of the deck steps to the regular product induces the exact
connected multiplication chart on every deck branch. -/
theorem exists_kummerTwistedProductSplitChart
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (τ : Fin q → A ≃ₐ[k] A)
    (hτ : ∀ i a, τ i (a ⊗ₜ[k] (1 : H)) = (kummerPrimitiveDeck hq ζ hζ i a) ⊗ₜ[k] (1 : H)) :
    ∃ E : (A ⊗[R] A) ≃ₐ[A] (Fin q → A ⊗[k] H),
      ∀ a b i, E (a ⊗ₜ[R] b) i = (a ⊗ₜ[k] (1 : H)) * productConstantCoaction k S H (τ i b) := by
  classical
  obtain ⟨d, E₀, hE₀, hd⟩ := exists_kummerProductSplitChart hq ζ hζ H
  obtain ⟨C, hC⟩ := exists_connectedProductChart (k := k) (B := S) (H := H)
  let e (i : Fin q) := kummerPrimitiveDeck hq ζ hζ i
  have he (i : Fin q) : (e i).toAlgHom = d i := by
    apply kummerExtension_algHom_ext hq
    exact (kummerPrimitiveDeck_coordinate hq ζ hζ i).trans (hd i).symm
  let a₀ := Algebra.TensorProduct.cancelBaseChange k S A A H
  let g (i : Fin q) : A ≃ₐ[k] A :=
    (Algebra.TensorProduct.congr ((e i).symm.restrictScalars k) (AlgEquiv.refl : H ≃ₐ[k] H)).trans (τ i)
  have hG (i : Fin q) (a : S) (h : H) : g i ((d i a) ⊗ₜ[k] h) = τ i (a ⊗ₜ[k] h) := by
    change τ i (((e i).symm (d i a)) ⊗ₜ[k] h) = _
    rw [← he i, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply]
  have hGBase (i : Fin q) (a : S) : g i (algebraMap S A a) = algebraMap S A a := by
    change τ i ((e i).symm a ⊗ₜ[k] (1 : H)) = a ⊗ₜ[k] (1 : H)
    rw [hτ]
    rw [show (kummerPrimitiveDeck hq ζ hζ i) ((e i).symm a) = a from (e i).apply_symm_apply a]
  let Q (i : Fin q) : A ≃ₐ[S] A := { (g i).toRingEquiv with commutes' := hGBase i }
  let c (i : Fin q) : (A ⊗[k] H) ≃ₐ[A] A ⊗[k] H :=
    a₀.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (Q i)).trans C)
  let E := E₀.trans (AlgEquiv.piCongrRight c)
  have hSimple (a b : S) (x y : H) (i : Fin q) :
      E ((a ⊗ₜ[k] x) ⊗ₜ[R] (b ⊗ₜ[k] y)) i =
        ((a ⊗ₜ[k] x) ⊗ₜ[k] (1 : H)) * productConstantCoaction k S H (τ i (b ⊗ₜ[k] y)) := by
    have hCancel (z : S) : a₀.symm (((a * z) ⊗ₜ[k] x) ⊗ₜ[k] y) =
        (a ⊗ₜ[k] x) ⊗ₜ[S] (z ⊗ₜ[k] y) := by
      apply a₀.injective
      rw [AlgEquiv.apply_symm_apply]
      change ((a * z) ⊗ₜ[k] x) ⊗ₜ[k] y = Algebra.TensorProduct.cancelBaseChange k S A A H
        ((a ⊗ₜ[k] x) ⊗ₜ[S] (z ⊗ₜ[k] y))
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def]
      change ((a * z) ⊗ₜ[k] x) ⊗ₜ[k] y = ((z ⊗ₜ[k] (1 : H)) * (a ⊗ₜ[k] x)) ⊗ₜ[k] y
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm z a]
    change c i (E₀ ((a ⊗ₜ[k] x) ⊗ₜ[R] (b ⊗ₜ[k] y)) i) = _
    rw [hE₀]
    change C ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (Q i))
      (a₀.symm (((a * d i b) ⊗ₜ[k] x) ⊗ₜ[k] y))) = _
    rw [hCancel, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, hC]
    change ((a ⊗ₜ[k] x) ⊗ₜ[k] (1 : H)) * productConstantCoaction k S H (g i (d i b ⊗ₜ[k] y)) = _
    rw [hG]
  have hZero : E 0 = 0 := map_zero E.toRingHom
  have hAdd (u v : A ⊗[R] A) : E (u + v) = E u + E v := map_add E.toRingHom u v
  refine ⟨E, fun a b i => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, hZero, Pi.zero_apply, zero_mul]
  | add a x ha hx => simp only [TensorProduct.add_tmul, hAdd, Pi.add_apply, ha, hx, add_mul]
  | tmul s h =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, hZero, map_zero, Pi.zero_apply, mul_zero]
    | add b y hb hy => simp only [TensorProduct.tmul_add, hAdd, map_add, Pi.add_apply, hb, hy, mul_add]
    | tmul t j => exact hSimple s t h j i

private def originalKummerBaseRing : CommRing R := inferInstance
local instance (priority := 4500) : CommRing R := originalKummerBaseRing
local instance (priority := 4500) : CommSemiring R := originalKummerBaseRing.toCommSemiring
local instance (priority := 4500) : AddCommMonoid R := originalKummerBaseRing.toAddCommMonoid
local instance (priority := 4500) : Module R R := Semiring.toModule
local instance (priority := 4500) : Module k R := Algebra.toModule

/-- The horizontal deck action and connected translation determine a genuine
affine differential torsor on the regular central product. -/
theorem exists_kummerDifferentialProductTorsor [Nontrivial A] [Module.FaithfullyFlat R A]
    [Algebra.FiniteType k H]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (dR : Derivation k R R) (D : Derivation k A A)
    (hD : ∀ a, D (algebraMap R A a) = algebraMap R A (dR a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k A c = a)
    (τ : Fin q → A ≃ₐ[k] A)
    (hτ : ∀ i a, τ i (a ⊗ₜ[k] (1 : H)) = (kummerPrimitiveDeck hq ζ hζ i a) ⊗ₜ[k] (1 : H))
    (hτD : ∀ i a, D (τ i a) = τ i (D a))
    (hρ : ∀ a, tensorDerivation D (productConstantCoaction k S H a) = productConstantCoaction k S H (D a)) :
    HasAffineDifferentialTorsor (k := k) (B := R) («S» := A) dR D hD hC := by
  letI : Algebra.FiniteType k (Fin q → H) := finiteType_deckCoordinateProduct
  obtain ⟨E, hE⟩ := exists_kummerTwistedProductSplitChart hq ζ hζ τ hτ
  exact exists_differentialTorsor_of_deckBranches (k := k) (B := R) («S» := A) (H := H) (ι := Fin q)
    dR D hD hC (fun i => (τ i).toAlgHom) hτD
    (productConstantCoaction k S H) hρ E hE

/-- A single horizontal cyclic generator with the correct Kummer coordinate
action supplies all of the branches of the affine central cover. -/
theorem exists_kummerDifferentialProductTorsor_of_generator [Nontrivial A] [Module.FaithfullyFlat R A]
    [Algebra.FiniteType k H]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (dR : Derivation k R R) (D : Derivation k A A)
    (hD : ∀ a, D (algebraMap R A a) = algebraMap R A (dR a))
    (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k A c = a)
    (E : A ≃ₐ[k] A)
    (hE : E (KummerExtension.power k q 1 ⊗ₜ[k] (1 : H)) =
      (algebraMap k S ζ * KummerExtension.power k q 1) ⊗ₜ[k] (1 : H))
    (hED : ∀ a, D (E a) = E (D a))
    (hρ : ∀ a, tensorDerivation D (productConstantCoaction k S H a) = productConstantCoaction k S H (D a)) :
    HasAffineDifferentialTorsor (k := k) (B := R) («S» := A) dR D hD hC :=
  exists_kummerDifferentialProductTorsor hq ζ hζ dR D hD hC (fun i => E ^ i.val)
    (kummerProductPowers_restrict hq ζ hζ E hE) (fun i => derivation_commutes_kummerProductPowers D E hED i.val) hρ

end EValuesFactorization
