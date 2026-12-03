import EValuesFactorization.AbsolutePolynomialDeckTorsor
import EValuesFactorization.AbsoluteStageDeckChart
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.RamifiedDeckDerivation

/-! The absolute differential torsor uses the original ramified stage. -/

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct Polynomial

namespace EValuesFactorization

variable {k S H : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing S] [Algebra k S] [Algebra (LaurentPolynomial k) S]
  [IsScalarTower k (LaurentPolynomial k) S]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] {q : ℕ}

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k q
local notation "P" => RamifiedRelativeStage k q S
local notation "J" => P ⊗[k] H
local notation "M" => Fin q → H[X]

local instance absoluteRamifiedRing : CommRing P := Algebra.TensorProduct.instCommRing

local instance absoluteRamifiedScalarAlgebra : Algebra k P := Algebra.TensorProduct.leftAlgebra

local instance absoluteRamifiedGroupRing : CommRing J := Algebra.TensorProduct.instCommRing

local instance absoluteRamifiedRightAlgebra : Algebra Q P := Algebra.TensorProduct.rightAlgebra

local instance absoluteRamifiedRightTower : IsScalarTower R Q P := Algebra.TensorProduct.right_isScalarTower

local instance absoluteRamifiedCoefficientTower : IsScalarTower k Q P :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k P x = (1 : S) ⊗ₜ[R] algebraMap k Q x
    rw [IsScalarTower.algebraMap_apply k R P, Algebra.TensorProduct.algebraMap_apply',
      ← IsScalarTower.algebraMap_apply k R Q]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The chart over the original Laurent base has the cyclic and additive
deck branches of the actual connected relative torsor. -/
theorem exists_absoluteRamifiedStageTorsor [IsDomain P] [Module.FaithfullyFlat R P]
    (hq : 0 < q) (ζ : k) (hζ : IsPrimitiveRoot ζ q)
    (dS : Derivation k S S)
    (hS : ∀ b, dS (algebraMap R S b) = algebraMap R S (laurentEulerDerivation b))
    (X : AffineHopfTorsor k Q P H) :
    let D := ramifiedRelativeStageEulerDerivation k hq dS hS
    ∀ (hX : ∀ a, tensorDerivation D (X.coaction a) = X.coaction (D a))
      (hC : ∀ a, D a = 0 → ∃ c : k, algebraMap k P c = a),
      ∃ (hD : ∀ b, D (algebraMap R P b) = algebraMap R P (laurentEulerDerivation b))
        (m : Function.Bijective (pvConstantMultiplication laurentEulerDerivation D hD)),
        letI := pvConstantHopfAlgebra laurentEulerDerivation D hD m hC
        let G := pvConstantAlgebra laurentEulerDerivation D hD
        ∃ (T : AffineHopfTorsor k R P G) (j : M ≃ₐ[k] G)
          (E : (P ⊗[R] P) ≃ₐ[P] (Fin q → J[X])),
          (∀ a, tensorDerivation D (T.coaction a) = T.coaction (D a)) ∧
          (∀ h : M, E (T.chart ((1 : P) ⊗ₜ[k] j h)) = polynomialDeckScalarExtension ((1 : P) ⊗ₜ[k] h)) ∧
          ∀ (a b : P) (i : Fin q) (x : k),
            (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) =
              (a ⊗ₜ[k] (1 : H)) * X.coaction (ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i)
                (kummerLogDeckUnit_pow hq ζ hζ i) x b) := by
  intro D hX hC
  letI : Algebra.FiniteType k H := X.group_finiteType
  letI : IsDomain J := tensorProduct_isDomain_of_isAlgClosed
  let d (i : Fin q) (x : k) : P ≃ₐ[R] P :=
    ramifiedRelativeDeck k (kummerLogDeckUnit hq ζ hζ i) (kummerLogDeckUnit_pow hq ζ hζ i) x
  have hD (b : R) : D (algebraMap R P b) = algebraMap R P (laurentEulerDerivation b) := by
    change D ((algebraMap R S b) ⊗ₜ[R] (1 : Q)) = (algebraMap R S (laurentEulerDerivation b)) ⊗ₜ[R] (1 : Q)
    rw [show D ((algebraMap R S b) ⊗ₜ[R] (1 : Q)) =
      dS (algebraMap R S b) ⊗ₜ[R] (1 : Q) +
        (algebraMap R S b) ⊗ₜ[R] ramifiedLogEulerDerivation k q 1 from
      ramifiedRelativeStageEulerDerivation_tmul k hq dS hS (algebraMap R S b) 1]
    rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero, hS]
  obtain ⟨_, E, _, hE⟩ := exists_absoluteStageDeckChart hq ζ hζ X.chart.symm
  let g (i : Fin q) (x : k) : P →ₐ[k] P := ((d i x).restrictScalars k).toAlgHom
  have hg (i : Fin q) (x : k) (a : P) : D (g i x a) = g i x (D a) :=
    ramifiedRelativeDeck_differential k hq (kummerLogDeckUnit hq ζ hζ i)
      (kummerLogDeckUnit_pow hq ζ hζ i) x dS hS a
  have hEval (a b : P) (i : Fin q) (x : k) :
      (E (a ⊗ₜ[R] b) i).eval (algebraMap k J x) = (a ⊗ₜ[k] (1 : H)) * X.coaction (g i x b) :=
    (hE a b i x).trans (X.chart_symm_apply a (d i x b))
  obtain ⟨m, T, j, hT, hMark⟩ := exists_absolutePolynomialDeckTorsor
    laurentEulerDerivation D hD hC g hg (X.coaction.restrictScalars k) hX E hEval
  exact ⟨hD, m, T, j, E, hT, hMark, hEval⟩

end EValuesFactorization
