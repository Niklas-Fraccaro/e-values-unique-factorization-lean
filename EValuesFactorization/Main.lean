import EValuesFactorization.Mixed
import EValuesFactorization.RittExistence
import EValuesFactorization.RittUnique
import EValuesFactorization.TensorContent
import EValuesFactorization.Values

/-! The conditional factorization results for the actual rings of E-values. -/

noncomputable section

namespace EValuesFactorization

section

variable {B E : Type*} [CommRing B] [IsDomain B] [CommRing E] [IsDomain E]

/-- Clearing denominators version of the intersection of the value ring and the scalar field. -/
def ScalarIntersection (f : B →+* E) : Prop :=
  ∀ (x : E) (a b : B), b ≠ 0 → f b * x = f a → ∃ c : B, f c = x

/-- All units of the localization belong to the image of the scalar fraction field. -/
def LocalizedScalarUnits (f : B →+* E) : Prop :=
  ∀ u : Localization (scalarDenominators f), IsUnit u → ∃ k, scalarFieldMap f k = u

variable {f : B →+* E} [IsDomain (Localization (scalarDenominators f))]

/-- Assemble (5) for the canonical localization. -/
def factorEquiv_of_localization (hf : Function.Injective f) (content : Content f)
    (intersection : ScalarIntersection f) (units : LocalizedScalarUnits f) :
    FactorClasses E ≃* (FactorClasses B × FactorClasses (Localization (scalarDenominators f))) :=
  factorEquiv content
    (scalarLocalization_of_isLocalization f hf (scalarFieldMap f) (scalarFieldMap_algebraMap f) units)
    (reflectsScalarDivisibility f hf intersection)

theorem existsUnique_mixedFactorization_of_localization
    {Line : Type*} [UniqueFactorizationMonoid (Localization (scalarDenominators f))]
    (hf : Function.Injective f) (content : Content f)
    (intersection : ScalarIntersection f) (units : LocalizedScalarUnits f)
    (simple : Line → FactorClasses B → Prop)
    (ritt : ∀ b, ∃! s, IsMixedFactorization simple b s) (x : FactorClasses E) :
    ∃! s, IsMixedFactorization (liftSimpleClass f simple) x s :=
  existsUnique_mixedFactorization content
    (scalarLocalization_of_isLocalization f hf (scalarFieldMap f) (scalarFieldMap_algebraMap f) units)
    (reflectsScalarDivisibility f hf intersection) simple ritt x

end

/-- The multiplication of nonzero broad E-values modulo units, under the §8 hypotheses. -/
def wideFactorEquiv (content : Content exponentialToWide)
    (intersection : ScalarIntersection exponentialToWide)
    (units : LocalizedScalarUnits exponentialToWide) :
    FactorClasses WideE.valueSubring ≃*
      (FactorClasses exponentialAlgebra × FactorClasses WideLocalizedValues) :=
  factorEquiv_of_localization exponentialToWide_injective content intersection units

/-- The same descent applies to strict E-values. -/
def strictFactorEquiv (content : Content exponentialToStrict)
    (intersection : ScalarIntersection exponentialToStrict)
    (units : LocalizedScalarUnits exponentialToStrict) :
    FactorClasses StrictEUnit.strictEValueSubring ≃*
      (FactorClasses exponentialAlgebra × FactorClasses StrictLocalizedValues) :=
  factorEquiv_of_localization exponentialToStrict_injective content intersection units

/-- Primality on the broad value ring, once the scalar and geometric inputs have been supplied. -/
theorem wide_prime_of_irreducible [UniqueFactorizationMonoid WideLocalizedValues]
    (content : Content exponentialToWide) (intersection : ScalarIntersection exponentialToWide)
    (units : LocalizedScalarUnits exponentialToWide)
    (scalarPrimes : ∀ a : exponentialAlgebra, Irreducible a → Prime a)
    {x : WideE.valueSubring} (hx : Irreducible x) : Prime x :=
  prime_of_irreducible_of_factorEquiv (wideFactorEquiv content intersection units) scalarPrimes hx

/-- Primality on the strict value ring with the same explicit inputs. -/
theorem strict_prime_of_irreducible [UniqueFactorizationMonoid StrictLocalizedValues]
    (content : Content exponentialToStrict) (intersection : ScalarIntersection exponentialToStrict)
    (units : LocalizedScalarUnits exponentialToStrict)
    (scalarPrimes : ∀ a : exponentialAlgebra, Irreducible a → Prime a)
    {x : StrictEUnit.strictEValueSubring} (hx : Irreducible x) : Prime x :=
  prime_of_irreducible_of_factorEquiv (strictFactorEquiv content intersection units) scalarPrimes hx

/-- Ritt's mixed factorization with rational lines as the labels of simple factors. -/
def RittFactorization : Prop :=
  ∀ b : FactorClasses exponentialAlgebra, ∃! s, IsMixedFactorization SimpleClassOnLine b s

/-- The mixed factorization assertion of Theorem 2 for broad E-values under the
scalar and geometric inputs of §8. -/
theorem wide_existsUnique_mixedFactorization [UniqueFactorizationMonoid WideLocalizedValues]
    (content : Content exponentialToWide) (intersection : ScalarIntersection exponentialToWide)
    (units : LocalizedScalarUnits exponentialToWide) (ritt : RittFactorization)
    (x : FactorClasses WideE.valueSubring) :
    ∃! s, IsMixedFactorization (liftSimpleClass exponentialToWide SimpleClassOnLine) x s :=
  existsUnique_mixedFactorization_of_localization exponentialToWide_injective
    content intersection units SimpleClassOnLine ritt x

/-- The mixed factorization assertion for strict E-values with the same inputs. -/
theorem strict_existsUnique_mixedFactorization [UniqueFactorizationMonoid StrictLocalizedValues]
    (content : Content exponentialToStrict) (intersection : ScalarIntersection exponentialToStrict)
    (units : LocalizedScalarUnits exponentialToStrict) (ritt : RittFactorization)
    (x : FactorClasses StrictEUnit.strictEValueSubring) :
    ∃! s, IsMixedFactorization (liftSimpleClass exponentialToStrict SimpleClassOnLine) x s :=
  existsUnique_mixedFactorization_of_localization exponentialToStrict_injective
    content intersection units SimpleClassOnLine ritt x

section TensorDecomposition

open scoped TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance descentExponentialAlgebra : Algebra k B := exponentialAlgebra.algebra
local instance descentExponentialModule : Module k B := exponentialAlgebra.algebra.toModule

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- The tensor decomposition supplies both content and scalar intersection for the descent. -/
theorem existsUnique_mixedFactorization_of_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k C]
    {E : Type*} [CommRing E] [IsDomain E] [Algebra B E]
    [IsDomain (Localization (scalarDenominators (algebraMap B E)))]
    [UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B E)))]
    (hf : Function.Injective (algebraMap B E)) (e : (B ⊗[k] C) ≃ₐ[B] E)
    (hgeo : ∀ (K : Type) [Field K] [Algebra k K], IsDomain (K ⊗[k] C))
    (units : LocalizedScalarUnits (algebraMap B E))
    (ritt : ∀ b : FactorClasses B, ∃ s, IsMixedFactorization SimpleClassOnLine b s)
    (x : FactorClasses E) :
    ∃! s, IsMixedFactorization (liftSimpleClass (algebraMap B E) SimpleClassOnLine) x s := by
  letI := hgeo k
  letI : Nontrivial C := (Algebra.TensorProduct.lid k C).injective.nontrivial
  exact existsUnique_mixedFactorization_of_localization hf
    (content_of_tensorDecomposition e (exponentialTensorContent hgeo))
    (scalarIntersection_of_tensorDecomposition e)
    units SimpleClassOnLine (fun b => ritt_existsUnique_mixedFactorization (ritt b)) x

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- Over the algebraic numbers the tensor decomposition of a domain supplies
the scalar content and intersection without a separate base-change hypothesis. -/
theorem existsUnique_mixedFactorization_of_algebraicComplex_tensorDecomposition
    {C : Type} [CommRing C] [Algebra k C]
    {E : Type*} [CommRing E] [IsDomain E] [Algebra B E]
    [IsDomain (Localization (scalarDenominators (algebraMap B E)))]
    [UniqueFactorizationMonoid (Localization (scalarDenominators (algebraMap B E)))]
    (hf : Function.Injective (algebraMap B E)) (e : (B ⊗[k] C) ≃ₐ[B] E)
    (units : LocalizedScalarUnits (algebraMap B E)) (bound : ExponentialStageFactorBound)
    (x : FactorClasses E) :
    ∃! s, IsMixedFactorization (liftSimpleClass (algebraMap B E) SimpleClassOnLine) x s := by
  letI : IsDomain C := isDomain_of_tensorDecomposition_right e
  exact existsUnique_mixedFactorization_of_localization hf
    (content_of_tensorDecomposition e exponentialTensorContent_of_isDomain)
    (scalarIntersection_of_tensorDecomposition e) units SimpleClassOnLine
    (ritt_existsUnique_of_stageFactorBound bound) x

end TensorDecomposition

end EValuesFactorization
