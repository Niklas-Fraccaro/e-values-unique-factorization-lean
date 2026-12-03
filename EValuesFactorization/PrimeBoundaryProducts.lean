import EValuesFactorization.BoundaryLocalEquations
import EValuesFactorization.BigCellLaurent

/-! Finite principal height-one supports determine a principal open up to radical. -/

namespace EValuesFactorization

noncomputable section

open Function IsLocalRing
open scoped TensorProduct

variable {H J : Type*} [CommRing H] [IsDomain H] [IsNoetherianRing H] [IsIntegrallyClosed H] [Fintype J]

set_option maxHeartbeats 2300000 in
/-- The product of prime equations for the discrete valuation boundary
cuts out the same principal open as the original equation. -/
theorem exists_powers_dividing_of_prime_boundary (b : H) (hb : b ≠ 0)
    (e : J → H) (he : ∀ j, Prime (e j)) (heDiv : ∀ j, e j ∣ b)
    (hCover : ∀ (P : Ideal H) [P.IsPrime], IsDiscreteValuationRing (Localization.AtPrime P) →
      b ∈ P → ∃ j, Ideal.span ({e j} : Set H) = P) :
    ∃ (m n : ℕ), (∏ j, e j) ∣ b ^ m ∧ b ∣ (∏ j, e j) ^ n := by
  classical
  let d := ∏ j, e j
  let P (j : J) := Ideal.span ({e j} : Set H)
  letI primeP (j : J) : (P j).IsPrime := (Ideal.span_singleton_prime (he j).ne_zero).mpr (he j)
  have hCount (j : J) : ∃ n : ℕ,
      algebraMap H (Localization.AtPrime (P j)) b ∣ algebraMap H (Localization.AtPrime (P j)) (e j) ^ n := by
    let S := Localization.AtPrime (P j)
    let f := algebraMap H S
    letI : IsNoetherianRing S := IsLocalization.isNoetherianRing (P j).primeCompl S inferInstance
    have hInjective : Injective f := IsLocalization.injective S (P j).primeCompl_le_nonZeroDivisors
    have hMax : maximalIdeal S = Ideal.span ({f (e j)} : Set S) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P j)]
      change Ideal.map f (Ideal.span ({e j} : Set H)) = _
      rw [Ideal.map_span, Set.image_singleton]
    have hNotField : ¬ IsField S := (IsLocalRing.isField_iff_maximalIdeal_eq.not).mpr (by
      intro hz
      have h := hMax.symm.trans hz
      exact (he j).ne_zero (hInjective (((Ideal.span_singleton_eq_bot).mp h).trans (map_zero f).symm)))
    have hPrincipal : (maximalIdeal S).IsPrincipal := by
      rw [hMax]
      exact ⟨⟨f (e j), rfl⟩⟩
    letI : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hNotField).out 4 0).mp hPrincipal
    have hI : Irreducible (f (e j)) := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hMax
    have hb' : f b ≠ 0 := fun h => hb (hInjective (h.trans (map_zero f).symm))
    exact (IsDiscreteValuationRing.associated_pow_irreducible hb' hI).imp fun _ h => h.dvd
  choose n hn using hCount
  refine ⟨Fintype.card J, ∑ j, n j, ?_, ?_⟩
  · have h : (∏ j, e j) ∣ ∏ _j : J, b :=
      Finset.prod_dvd_prod_of_dvd e (fun _ => b) fun j _ => heDiv j
    rwa [Finset.prod_const, Finset.card_univ] at h
  · apply dvd_of_dvd_in_discreteValuationLocalizations hb
    intro Q hQ hQdvr
    by_cases h : b ∈ Q
    · obtain ⟨j, hj⟩ := hCover Q hQdvr h
      change P j = Q at hj
      subst Q
      have hLe : n j ≤ ∑ j, n j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have heProd : e j ∣ d := Finset.dvd_prod_of_mem e (Finset.mem_univ j)
      rw [map_pow]
      exact (hn j).trans ((pow_dvd_pow _ hLe).trans (pow_dvd_pow_of_dvd (map_dvd _ heProd) _))
    · exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ Q b).mpr h).dvd

universe u
attribute [local instance] tensorProduct_isDomain_of_isAlgClosed
variable {k R A : Type u} [Field k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] [Algebra k R]
  [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra k A] [Algebra.FiniteType k A]

/-- A Laurent-polynomial chart and prime equations cutting out all its
discrete valuation boundary primes give factoriality after tensoring. -/
theorem uniqueFactorizationMonoid_tensor_of_laurentChart_primeBoundary
    (b : A) (hb : b ≠ 0) {r m n : ℕ}
    (chart : Localization.Away b ≃ₐ[k] MvPolynomial (Fin m) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)))
    (e : J → A) (he : ∀ j, Prime (e j)) (heDiv : ∀ j, e j ∣ b)
    (hCover : ∀ (P : Ideal A) [P.IsPrime], IsDiscreteValuationRing (Localization.AtPrime P) →
      b ∈ P → ∃ j, Ideal.span ({e j} : Set A) = P) :
    UniqueFactorizationMonoid (R ⊗[k] A) := by
  classical
  obtain ⟨i, j, hDiv, hDiv'⟩ := exists_powers_dividing_of_prime_boundary b hb e he heDiv hCover
  let E : Multiset A := (Finset.univ : Finset J).val.map e
  have hE : E.prod = ∏ j, e j := rfl
  apply uniqueFactorizationMonoid_tensor_of_laurentBigCell chart E
  · intro p hp
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
    exact he r
  · intro p
    rw [hE]
    constructor
    · intro hz
      have h := map_dvd p hDiv
      rw [hz, zero_dvd_iff, map_pow] at h
      exact pow_eq_zero h
    · intro hz
      have h := map_dvd p hDiv'
      rw [hz, zero_dvd_iff, map_pow] at h
      exact pow_eq_zero h

end

end EValuesFactorization
