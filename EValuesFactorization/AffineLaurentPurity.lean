import EValuesFactorization.AffineSpacePurity
import EValuesFactorization.LaurentBigCellTensor
import EValuesFactorization.LaurentLatticeCoordinates
import EValuesFactorization.LaurentLinePurity

/-! Height-one purity for finite normal covers of split affine-torus cells. -/

namespace EValuesFactorization

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Finite normal covers of a split torus over a countable characteristic-zero
field are étale when they are unramified in codimension one. -/
theorem heightOnePurity_laurentLattice_of_countable
    (k : Type) [Field k] [CharZero k] [Countable k] (r : ℕ) :
    HeightOnePurityForFiniteNormalDomains (LaurentLattice (Fin r) k) := by
  induction r with
  | zero =>
      exact (heightOnePurityForFiniteNormalDomains_of_pid k).of_ringEquiv
        (laurentLatticeZeroEquiv k).symm.toRingEquiv
  | succ r ih =>
      let R := LaurentLattice (Fin r) k
      letI : Countable R := inferInstanceAs (Countable ((Fin r →₀ ℤ) →₀ k))
      letI : Countable (FractionRing R) := countable_fractionRing R
      letI : Algebra ℚ R := ((algebraMap k R).comp (Rat.castHom k)).toAlgebra
      letI : IsNoetherianRing R := IsLocalization.isNoetherianRing
        (laurentMonomialDenominators (Fin r) k) R inferInstance
      letI : IsIntegrallyClosed (MvPolynomial (Fin r) k) :=
        isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
      letI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R
        (laurentMonomialDenominators (Fin r) k) (laurentMonomialDenominators_le_nonZeroDivisors (Fin r) k)
      exact ih.laurentPolynomial.of_ringEquiv (laurentLatticeFinSuccEquiv k r).symm.toRingEquiv

set_option maxHeartbeats 1400000 in
/-- Purity holds over a product of an affine space and a split torus over a
countable characteristic-zero field. -/
theorem heightOnePurity_affineLaurent_of_countable
    (k : Type) [Field k] [CharZero k] [Countable k] (r n : ℕ) :
    HeightOnePurityForFiniteNormalDomains (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) := by
  let R := LaurentLattice (Fin r) k
  letI : Countable R := inferInstanceAs (Countable ((Fin r →₀ ℤ) →₀ k))
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing
    (laurentMonomialDenominators (Fin r) k) R inferInstance
  letI : IsIntegrallyClosed (MvPolynomial (Fin r) k) :=
    isIntegrallyClosed_mvPolynomial_of_infinite_field (k := k)
  letI : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R
    (laurentMonomialDenominators (Fin r) k) (laurentMonomialDenominators_le_nonZeroDivisors (Fin r) k)
  exact (heightOnePurity_laurentLattice_of_countable k r).mvPolynomial (K := k) (Fin n)

/-- Every principal big cell given by affine and split-torus coordinates
satisfies the height-one criterion for its finite normal covers. -/
theorem HasLaurentBigCell.exists_heightOnePurity
    {k A : Type} [Field k] [CharZero k] [Countable k] [CommRing A] [Algebra k A]
    (h : HasLaurentBigCell k A) :
    ∃ a : A, a ≠ 0 ∧ HeightOnePurityForFiniteNormalDomains (Localization.Away a) := by
  obtain ⟨a, ha, r, n, ⟨e⟩⟩ := h.exists_mixedChart
  exact ⟨a, ha, (heightOnePurity_affineLaurent_of_countable k r n).of_ringEquiv e.symm.toRingEquiv⟩

end

end EValuesFactorization
