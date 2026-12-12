import EValuesFactorization.BigCellPurity
import EValuesFactorization.BigCellLocalizationPurity
import EValuesFactorization.ExponentialStageBigCell
import EValuesFactorization.ValueCountability
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! Purity on the original finite stages of the value rings. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

local notation "k" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

local instance actualStagePurityCoefficients : Algebra k B := exponentialAlgebra.algebra
local instance actualStagePurityGroundClosed : IsAlgClosed k := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance actualStagePurityLattice (G : AddSubgroup k) : Algebra k (exponentialSubgroupAlgebra G) :=
  (exponentialSubgroupAlgebra G).algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul finiteCoordinateRing finiteCoordinateScalar
set_option synthInstance.maxHeartbeats 150000

set_option maxHeartbeats 1300000 in
/-- The finite polynomial and semisimple coordinates admit automorphisms
relating all pairs of rational points. -/
theorem SemisimpleTensorCoordinates.finiteCoordinate_transitivePointAutomorphisms
    {k₁ C J : Type} [Field k₁] [CommRing C] [Algebra k₁ C]
    (F : SemisimpleTensorCoordinates k₁ C) (s : Finset J) (t : Finset F.index) :
    HasTransitivePointAutomorphisms k₁ (finiteValueCoordinateAlgebra F.factor s t) := by
  classical
  have hFactor (i : F.index) : HasTransitivePointAutomorphisms k₁ (F.factor i) := by
    obtain ⟨G, ⟨u⟩⟩ := F.model i
    letI := G.ring
    letI := G.hopf
    exact (transitivePointAutomorphisms_of_hopfAlgebra k₁ G.carrier).of_equiv u
  exact (transitivePointAutomorphisms_mvPolynomial k₁ s).tensor
    (transitivePointAutomorphisms_finiteTensor fun i : t => hFactor i.val)

set_option maxHeartbeats 1500000 in
/-- The products of polynomial, semisimple and exponential coordinates at a
finite value stage admit transitive automorphisms on their rational points. -/
theorem FiniteValueStageTower.stage_transitivePointAutomorphisms
    {E C J : Type} [CommRing E] [CommRing C] [Algebra k E] [Algebra k C]
    {e : ValueStageChart k B E C J} {F : SemisimpleTensorCoordinates k C}
    (T : FiniteValueStageTower e F.factor) (n : ℕ) :
    HasTransitivePointAutomorphisms k (T.stage n) := by
  have hCoordinates : HasTransitivePointAutomorphisms k
      (finiteValueCoordinateAlgebra F.factor (T.polynomialSupport n) (T.factors n)) :=
    F.finiteCoordinate_transitivePointAutomorphisms (T.polynomialSupport n) (T.factors n)
  obtain ⟨r, ⟨u⟩⟩ := exponentialSubgroup_exists_integer_exponent_model
    (T.lattice n) (T.lattice_fg n) exponentialIndependence
  have hExponential : HasTransitivePointAutomorphisms k (exponentialSubgroupAlgebra (T.lattice n)) :=
    (transitivePointAutomorphisms_of_hopfAlgebra k (LaurentLattice (Fin r) k)).of_equiv u
  exact (hExponential.tensor hCoordinates).of_equiv (T.stageEquiv n)

set_option maxHeartbeats 1550000 in
/-- Finite normal covers of each original finite value stage are étale
whenever they are unramified at its height-one primes. -/
theorem FiniteValueStageTower.stage_heightOnePurity
    {E C J : Type} [CommRing E] [IsDomain E] [CommRing C] [Algebra k E] [Algebra k C]
    {e : ValueStageChart k B E C J} {F : SemisimpleTensorCoordinates k C}
    (T : FiniteValueStageTower e F.factor) (n : ℕ) :
    HeightOnePurityForFiniteNormalDomains (T.stage n) := by
  letI : Countable k := algebraicComplex_countable
  letI : Algebra.FiniteType k (T.stage n) := T.stage_finiteType F.factor_geometricallyFactorial n
  exact (T.stage_hasLaurentBigCell n).heightOnePurity_of_transitivePointAutomorphisms
    (T.stage_transitivePointAutomorphisms n)

set_option maxHeartbeats 1550000 in
/-- Purity holds on every localization of an original finite value stage at
nonzero denominators. -/
theorem FiniteValueStageTower.stage_heightOnePurity_localization
    {E C J S : Type} [CommRing E] [IsDomain E] [CommRing C] [Algebra k E] [Algebra k C]
    {e : ValueStageChart k B E C J} {F : SemisimpleTensorCoordinates k C}
    (T : FiniteValueStageTower e F.factor) (n : ℕ)
    [CommRing S] [IsDomain S] [Algebra (T.stage n) S]
    (M : Submonoid (T.stage n)) [IsLocalization M S] (hM : M ≤ nonZeroDivisors (T.stage n)) :
    HeightOnePurityForFiniteNormalDomains S := by
  letI : Algebra.FiniteType k (T.stage n) := T.stage_finiteType F.factor_geometricallyFactorial n
  exact (T.stage_hasLaurentBigCell n).heightOnePurity_localization
    (T.stage_transitivePointAutomorphisms n) M hM

end

end EValuesFactorization
