import EValuesFactorization.BigCellLaurent
import EValuesFactorization.LaurentValueConjugates

/-! Polynomial coordinates and Laurent containment in a compatible fraction model. -/

namespace EValuesFactorization

noncomputable section

variable {K ι F : Type*} [Field K] [Field F] [Algebra K F]

local notation "P" => MvPolynomial ι K
local notation "L" => LaurentLattice ι K
local notation "J" => FractionRing (LaurentLattice ι K)

/-- Transport the Laurent variables through a chosen isomorphism of fraction fields. -/
def laurentFractionCoordinate (e : J ≃ₐ[K] F) (i : ι) : F :=
  e (algebraMap L J (polynomialToLaurentLattice (MvPolynomial.X i)))

private theorem aeval_laurentFractionCoordinate (e : J ≃ₐ[K] F) (p : P) :
    MvPolynomial.aeval (laurentFractionCoordinate e) p = e (algebraMap L J (polynomialToLaurentLattice p)) := by
  letI : IsScalarTower K P L := laurentLattice_scalarTower
  let g : P →ₐ[K] F := (e.toAlgHom.comp (IsScalarTower.toAlgHom K L J)).comp (IsScalarTower.toAlgHom K P L)
  have hg : MvPolynomial.aeval (laurentFractionCoordinate e) = g := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ _
  exact AlgHom.congr_fun hg p

theorem algebraicIndependent_laurentFractionCoordinate (e : J ≃ₐ[K] F) :
    AlgebraicIndependent K (laurentFractionCoordinate e) := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  intro p q hpq
  rw [aeval_laurentFractionCoordinate, aeval_laurentFractionCoordinate] at hpq
  exact polynomialToLaurentLattice_injective ι K ((IsFractionRing.injective L J) (e.injective hpq))

/-- All Laurent polynomials use only field scalars, the transported coordinates,
and the inverses of those coordinates. -/
theorem mem_coordinateLaurentSubring_of_laurentFractionModel (e : J ≃ₐ[K] F) (p : L) :
    e (algebraMap L J p) ∈ coordinateLaurentSubring (K := K) (laurentFractionCoordinate e) := by
  classical
  let x := laurentFractionCoordinate e
  let R := coordinateLaurentSubring (K := K) x
  let j := e.toAlgHom.comp (IsScalarTower.toAlgHom K L J)
  have hK (a : K) : algebraMap K F a ∈ R := Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  have hx (i : ι) : x i ∈ R := Subring.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))
  have hxInv (i : ι) : (x i)⁻¹ ∈ R := Subring.subset_closure (Or.inr (Or.inr ⟨i, rfl⟩))
  letI : Algebra K R := ((algebraMap K F).codRestrict R hK).toAlgebra
  let a : P →ₐ[K] R := MvPolynomial.aeval fun i => (⟨x i, hx i⟩ : R)
  let r : R →ₐ[K] F :=
    { R.subtype with commutes' := fun _ => rfl }
  have ha : r.comp a = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, a, MvPolynomial.aeval_X]
    rfl
  obtain ⟨d, q, hq⟩ := exists_monomial_mul_eq_polynomialToLaurentLattice p
  let m := MvPolynomial.monomial d (1 : K)
  have hDen : j (polynomialToLaurentLattice m) ≠ 0 := by
    apply (map_ne_zero_iff j (e.injective.comp (IsFractionRing.injective L J))).mpr
    apply (map_ne_zero_iff polynomialToLaurentLattice (polynomialToLaurentLattice_injective ι K)).mpr
    intro hm
    have hc := congrArg (MvPolynomial.coeff d) hm
    exact one_ne_zero (by simpa only [m, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] using hc)
  have hMul : j p * j (polynomialToLaurentLattice m) = j (polynomialToLaurentLattice q) := by
    rw [← map_mul]
    exact congrArg j hq
  have hNum : j (polynomialToLaurentLattice q) ∈ R := by
    change e (algebraMap L J (polynomialToLaurentLattice q)) ∈ R
    rw [← aeval_laurentFractionCoordinate e q, ← ha]
    exact (a q).property
  have hInv : (j (polynomialToLaurentLattice m))⁻¹ ∈ R := by
    change (e (algebraMap L J (polynomialToLaurentLattice m)))⁻¹ ∈ R
    rw [← aeval_laurentFractionCoordinate, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod, ← Finset.prod_inv_distrib]
    refine R.prod_mem fun i _ => ?_
    rw [← inv_pow]
    exact R.pow_mem (hxInv i) _
  change j p ∈ R
  rw [(eq_div_iff hDen).mpr hMul, div_eq_mul_inv]
  exact R.mul_mem hNum hInv

end

end EValuesFactorization
