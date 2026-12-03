import EValuesFactorization.PrimeBoundaryProducts
import EValuesFactorization.PrimeEquationsFromBoundaryCurves
import EValuesFactorization.PrimitiveCurveBoundaryRadical

/-! Laurent chart factoriality from the order-one translated boundary curves. -/

namespace EValuesFactorization

noncomputable section

open Function
open scoped Polynomial TensorProduct
universe u
attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k R A D : Type u} {I : Type*} [Field k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [IsNoetherianRing R] [Algebra k R]
  [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra k A] [Algebra.FiniteType k A]
  [CommRing D] [IsDomain D] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2700000 in
/-- The exact polynomial first-order identities along the boundary curves
make the Laurent chart stage factorial after adjoining it to a factorial
coefficient stage. -/
theorem uniqueFactorizationMonoid_tensor_of_laurentChart_boundaryCurves
    (b : A) (hb : b ≠ 0) {r l n : ℕ}
    (chart : Localization.Away b ≃ₐ[k] MvPolynomial (Fin l) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)))
    (P : I → Ideal A) (hPrime : ∀ i, (P i).IsPrime)
    (hRad : (Ideal.span ({b} : Set A)).radical = ⨅ i, P i)
    (f : I → A →+* D[X]) (hf : ∀ i, Injective (f i))
    (hCenter : ∀ i x, x ∈ P i ↔ (f i x).coeff 0 = 0)
    (a : I → A) (m : I → ℕ)
    (hChartUnit : ∀ i, IsUnit (algebraMap A (Localization.Away b) (a i)))
    (c : I → I → Dˣ)
    (hOrder : ∀ i j, f j (a i) = Polynomial.C (c i j : D) * Polynomial.X ^ (if i = j then 1 else 0) *
      f j b ^ m i) :
    UniqueFactorizationMonoid (R ⊗[k] A) := by
  classical
  letI primeP (i : I) := hPrime i
  let J := {i : I // IsDiscreteValuationRing (Localization.AtPrime (P i))}
  letI : Fintype J := inferInstance
  have hPrimeEquation (j : J) : ∃ e : A, Prime e ∧ Ideal.span ({e} : Set A) = P j.val := by
    obtain ⟨e, _, he, h⟩ := exists_prime_equation_of_boundaryCurves P hPrime b hb hRad f hf hCenter
      (a j.val) (m j.val) (hChartUnit j.val) j.val (c j.val) (hOrder j.val) j.prop
    exact ⟨e, he, h⟩
  choose e he hEq using hPrimeEquation
  have hbP (i : I) : b ∈ P i :=
    (iInf_le P i) (hRad ▸ Ideal.le_radical (Ideal.subset_span (by simp)))
  have hDiv (j : J) : e j ∣ b := Ideal.mem_span_singleton.mp ((hEq j).symm ▸ hbP j.val)
  apply uniqueFactorizationMonoid_tensor_of_laurentChart_primeBoundary b hb chart e he hDiv
  intro Q hQ hDVR hbQ
  letI := hDVR
  have hLe : (Ideal.span ({b} : Set A)).radical ≤ Q :=
    (‹Q.IsPrime›.radical_le_iff).mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbQ))
  have hInf : (Finset.univ : Finset I).inf P ≤ Q := by
    rwa [Finset.inf_univ_eq_iInf, ← hRad]
  obtain ⟨i, _, hi⟩ := ‹Q.IsPrime›.inf_le'.mp hInf
  have hNonzero : P i ≠ ⊥ := fun h => hb (Ideal.mem_bot.mp (h ▸ hbP i))
  have hP : P i = Q := eq_of_nonzero_prime_below_discreteValuationLocalization (P i) Q hNonzero hi
  subst Q
  exact ⟨⟨i, hDVR⟩, hEq _⟩

/-- Simple-cell vanishing detection and the primitive coroot orders give
tensor factoriality of a Laurent chart stage. -/
theorem uniqueFactorizationMonoid_tensor_of_laurentChart_simpleBoundaryCurves
    (b : A) (hb : b ≠ 0) {r l n : ℕ}
    (chart : Localization.Away b ≃ₐ[k] MvPolynomial (Fin l) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)))
    (P : I → Ideal A) (hPrime : ∀ i, (P i).IsPrime)
    (hDetect : ∀ x : A, (∀ i, x ∈ P i) → ∀ p : A →ₐ[k] k, p b = 0 → p x = 0)
    (f : I → A →+* D[X]) (hf : ∀ i, Injective (f i))
    (hCenter : ∀ i x, x ∈ P i ↔ (f i x).coeff 0 = 0)
    (a : I → A) (m : I → ℕ)
    (hChartUnit : ∀ i, IsUnit (algebraMap A (Localization.Away b) (a i)))
    (c : I → I → Dˣ)
    (hOrder : ∀ i j, f j (a i) = Polynomial.C (c i j : D) * Polynomial.X ^ (if i = j then 1 else 0) *
      f j b ^ m i) :
    UniqueFactorizationMonoid (R ⊗[k] A) := by
  have hRad := radical_eq_iInf_of_primitive_curve_boundary b P hPrime hDetect f hCenter a m
    (fun i => (c i i : D)) hChartUnit (fun i => by simpa using hOrder i i)
  exact uniqueFactorizationMonoid_tensor_of_laurentChart_boundaryCurves b hb chart P hPrime hRad f hf hCenter
    a m hChartUnit c hOrder

end

end EValuesFactorization
