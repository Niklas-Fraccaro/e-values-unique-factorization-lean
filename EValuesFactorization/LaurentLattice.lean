import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! The multivariate Laurent algebra is the localization of the polynomial
algebra at its monomials. The variables need not form a finite type. -/

namespace EValuesFactorization

noncomputable section

private def integerExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp] private theorem integerExponents_apply {ι : Type*} (d : ι →₀ ℕ) (i : ι) :
    integerExponents ι d i = (d i : ℤ) := rfl

private theorem integerExponents_injective (ι : Type*) : Function.Injective (integerExponents ι) := by
  intro a b h
  ext i
  exact Int.ofNat_inj.mp (congrArg (fun x : ι →₀ ℤ => x i) h)

/-- One nonnegative exponent vector shifts every exponent in a finite support
to the nonnegative orthant. -/
theorem exists_nonnegative_exponent_shift {ι : Type*} (s : Finset (ι →₀ ℤ)) :
    ∃ d : ι →₀ ℕ, ∀ e ∈ s, ∀ i, 0 ≤ e i + (d i : ℤ) := by
  classical
  let d : ι →₀ ℕ := ∑ e ∈ s, e.mapRange Int.natAbs rfl
  refine ⟨d, fun e he i => ?_⟩
  have hd : (e i).natAbs ≤ d i := by
    rw [show d i = ∑ f ∈ s, (f i).natAbs from by simp [d, Finsupp.finset_sum_apply]]
    exact Finset.single_le_sum (f := fun f => (f i).natAbs) (fun _ _ => Nat.zero_le _) he
  have hneg : -(e i) ≤ ((e i).natAbs : ℤ) := by
    have h : -(e i) ≤ ((-(e i)).natAbs : ℤ) := Int.le_natAbs
    simpa only [Int.natAbs_neg] using h
  omega

/-- The multivariate Laurent algebra with integral exponent vectors. -/
abbrev LaurentLattice (ι R : Type*) [CommSemiring R] := AddMonoidAlgebra R (ι →₀ ℤ)

/-- Inclusion of the subalgebra with nonnegative exponents. -/
def polynomialToLaurentLattice {ι R : Type*} [CommSemiring R] :
    MvPolynomial ι R →+* LaurentLattice ι R :=
  AddMonoidAlgebra.mapDomainRingHom R (integerExponents ι)

theorem polynomialToLaurentLattice_injective (ι R : Type*) [CommSemiring R] :
    Function.Injective (polynomialToLaurentLattice (ι := ι) (R := R)) :=
  Finsupp.mapDomain_injective (integerExponents_injective ι)

private theorem polynomialToLaurentLattice_monomial {ι R : Type*} [CommSemiring R]
    (d : ι →₀ ℕ) (c : R) :
    polynomialToLaurentLattice (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (integerExponents ι d) c :=
  Finsupp.mapDomain_single

/-- Multiplying any Laurent polynomial by a suitable monomial gives an
ordinary multivariate polynomial. -/
theorem exists_monomial_mul_eq_polynomialToLaurentLattice {ι R : Type*} [CommSemiring R]
    (f : LaurentLattice ι R) :
    ∃ (d : ι →₀ ℕ) (p : MvPolynomial ι R),
      f * polynomialToLaurentLattice (MvPolynomial.monomial d 1) = polynomialToLaurentLattice p := by
  classical
  obtain ⟨d, hd⟩ := exists_nonnegative_exponent_shift f.support
  let shifted : (ι →₀ ℤ) → (ι →₀ ℕ) :=
    fun e => (e + integerExponents ι d).mapRange Int.toNat rfl
  refine ⟨d, ∑ e ∈ f.support, MvPolynomial.monomial (shifted e) (f e), ?_⟩
  calc
    f * polynomialToLaurentLattice (MvPolynomial.monomial d 1) =
        (∑ e ∈ f.support, AddMonoidAlgebra.single e (f e)) *
          polynomialToLaurentLattice (MvPolynomial.monomial d 1) := by
      rw [show (∑ e ∈ f.support, AddMonoidAlgebra.single e (f e)) = f from Finsupp.sum_single f]
    _ = polynomialToLaurentLattice (∑ e ∈ f.support, MvPolynomial.monomial (shifted e) (f e)) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [polynomialToLaurentLattice_monomial, AddMonoidAlgebra.single_mul_single, mul_one,
        polynomialToLaurentLattice_monomial]
      congr 1
      ext i
      exact (Int.toNat_of_nonneg (hd e he i)).symm

/-- Monomials with coefficient one, the denominators for the Laurent algebra. -/
def laurentMonomialDenominators (ι R : Type*) [CommSemiring R] : Submonoid (MvPolynomial ι R) where
  carrier := Set.range (fun d : ι →₀ ℕ => MvPolynomial.monomial d (1 : R))
  one_mem' := ⟨0, MvPolynomial.one_def.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [MvPolynomial.monomial_mul, mul_one]⟩

theorem laurentMonomialDenominators_eq_closure (ι R : Type*) [CommSemiring R] :
    laurentMonomialDenominators ι R =
      Submonoid.closure (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) := by
  apply le_antisymm
  · rintro p ⟨d, rfl⟩
    change MvPolynomial.monomial d (1 : R) ∈ _
    rw [MvPolynomial.monic_monomial_eq, Finsupp.prod]
    refine Submonoid.prod_mem _ (fun i _ => ?_)
    have hi : MvPolynomial.X i ∈ Set.range (MvPolynomial.X : ι → MvPolynomial ι R) :=
      Set.mem_range_self i
    exact Submonoid.pow_mem _ (Submonoid.subset_closure hi) _
  · apply Submonoid.closure_le.mpr
    rintro p ⟨i, rfl⟩
    exact ⟨Finsupp.single i 1, rfl⟩

instance laurentLatticeAlgebra (ι R : Type*) [CommSemiring R] :
    Algebra (MvPolynomial ι R) (LaurentLattice ι R) :=
  polynomialToLaurentLattice.toAlgebra

@[simp] theorem laurentLattice_algebraMap (ι R : Type*) [CommSemiring R] :
    algebraMap (MvPolynomial ι R) (LaurentLattice ι R) = polynomialToLaurentLattice := rfl

/-- The multivariate Laurent algebra is the localization at monomials. -/
instance laurentLattice_isLocalization (ι R : Type*) [CommSemiring R] :
    IsLocalization (laurentMonomialDenominators ι R) (LaurentLattice ι R) where
  map_units' := by
    rintro ⟨_, d, rfl⟩
    rw [laurentLattice_algebraMap, polynomialToLaurentLattice_monomial]
    refine isUnit_of_mul_eq_one _ (AddMonoidAlgebra.single (-(integerExponents ι d)) 1) ?_
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  surj' := by
    intro f
    obtain ⟨d, p, hp⟩ := exists_monomial_mul_eq_polynomialToLaurentLattice f
    exact ⟨(p, ⟨MvPolynomial.monomial d 1, ⟨d, rfl⟩⟩), hp⟩
  exists_of_eq h := by
    rw [laurentLattice_algebraMap] at h
    rw [polynomialToLaurentLattice_injective ι R h]
    exact ⟨1, rfl⟩

theorem laurentMonomialDenominators_le_nonZeroDivisors (ι R : Type*) [CommRing R] [IsDomain R] :
    laurentMonomialDenominators ι R ≤ nonZeroDivisors (MvPolynomial ι R) := by
  rintro p ⟨d, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => one_ne_zero (MvPolynomial.monomial_eq_zero.mp h))

instance laurentLattice_isDomain (ι R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (LaurentLattice ι R) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (laurentMonomialDenominators_le_nonZeroDivisors ι R)

end

end EValuesFactorization
