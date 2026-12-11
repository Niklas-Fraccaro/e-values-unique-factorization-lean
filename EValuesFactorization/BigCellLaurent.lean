import EValuesFactorization.BigCellBaseChange
import EValuesFactorization.BigCellBoundaryOpen
import EValuesFactorization.LaurentLattice
import WideE.TensorLocalization
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! A split torus times affine space is a principal open of affine space. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

section Laurent

variable {R ι : Type*} [CommRing R] [Fintype ι]

local notation "P" => MvPolynomial ι R
local notation "L" => LaurentLattice ι R
local notation "D" => laurentMonomialDenominators ι R
local notation "d" => (∏ i : ι, (MvPolynomial.X i : P))

/-- In finitely many variables, the Laurent lattice inverts the single product of the variables. -/
theorem laurentLattice_isLocalizationAway_variables :
    IsLocalization.Away d L := by
  classical
  have hd : d ∈ D := by
    rw [laurentMonomialDenominators_eq_closure]
    exact Submonoid.prod_mem _ (fun i _ => Submonoid.subset_closure (Set.mem_range_self i))
  let E : Submonoid P :=
    { carrier := {x | ∃ n : ℕ, x ∣ d ^ n}
      one_mem' := ⟨0, one_dvd _⟩
      mul_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        exact ⟨i + j, by rw [pow_add]; exact mul_dvd_mul hi hj⟩ }
  have hDE : D ≤ E := by
    rw [laurentMonomialDenominators_eq_closure]
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨1, by rw [pow_one]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact IsLocalization.map_units (M := D) L ⟨d ^ n, (D).pow_mem hd n⟩
  · intro y
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.surj D y
    obtain ⟨n, x, hx⟩ := hDE s.property
    refine ⟨(a * x, ⟨d ^ n, n, rfl⟩), ?_⟩
    change y * algebraMap P L (d ^ n) = algebraMap P L (a * x)
    rw [hx, map_mul, ← mul_assoc, hy, map_mul]
  · intro a b hab
    have h : a = b := polynomialToLaurentLattice_injective ι R hab
    exact ⟨1, h ▸ rfl⟩

omit [Fintype ι] in
/-- Polynomial inclusion respects the Laurent coefficient embedding. -/
theorem laurentLattice_scalarTower : IsScalarTower R P L :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change (Finsupp.single (0 : ι →₀ ℤ) c) =
      Finsupp.mapDomain _ (Finsupp.single (0 : ι →₀ ℕ) c)
    rw [Finsupp.mapDomain_single, map_zero]

/-- In the same finite variables, localization and the Laurent lattice
are isomorphic over the coefficient ring. -/
def finiteLaurentLatticeAwayEquiv : Localization.Away d ≃ₐ[R] L := by
  letI : IsLocalization.Away d L := laurentLattice_isLocalizationAway_variables
  letI : IsScalarTower R P L := laurentLattice_scalarTower
  exact (IsLocalization.algEquiv (Submonoid.powers d) (Localization.Away d) L).restrictScalars R

end Laurent

section Polynomial

variable {k α ι : Type*} [Field k] [Fintype ι]

attribute [local instance 2000] Algebra.toSMul Algebra.toModule

set_option maxHeartbeats 1000000 in
/-- Polynomial coordinates over a finite Laurent lattice are the localization
of a polynomial algebra at the product of the Laurent variables. -/
theorem exists_polynomialAway_of_polynomialLaurent_with_denominator :
    ∃ (d : MvPolynomial (α ⊕ ι) k), d ≠ 0 ∧
      Nonempty (Localization.Away d ≃ₐ[k] MvPolynomial α (LaurentLattice ι k)) ∧
      d = ∏ i : ι, MvPolynomial.X (Sum.inr i) := by
  classical
  let P := MvPolynomial ι k
  let C := MvPolynomial α k
  let d : P := ∏ i : ι, MvPolynomial.X i
  let A := Localization.Away d
  let B := P ⊗[k] C
  let S := A ⊗[k] C
  let ρ : B →ₐ[k] S := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P A) (AlgHom.id k C)
  let ρRing : B →+* S := ρ.toRingHom
  letI : Algebra B S := RingHom.toAlgebra (R := B) (S := S) ρRing
  let a := algebraMap P B d
  letI : IsLocalization.Away a S := WideE.constantTensor_isLocalizationAway d
  let u : B ≃ₐ[k] MvPolynomial (α ⊕ ι) k :=
    ((MvPolynomial.algebraTensorAlgEquiv k P).restrictScalars k).trans
      (MvPolynomial.sumAlgEquiv k α ι).symm
  let U := MvPolynomial (α ⊕ ι) k
  let e := u a
  let uρ : U →+* S := ρRing.comp u.symm.toRingHom
  letI : Algebra U S := RingHom.toAlgebra (R := U) (S := S) uρ
  letI : IsScalarTower k U S := IsScalarTower.of_algebraMap_eq (R := k) (S := U) (A := S) fun c => by
    change algebraMap k S c = ρ (u.symm (algebraMap k U c))
    rw [u.symm.commutes, ρ.commutes]
  letI : IsLocalization.Away e S := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (S := S) (Submonoid.powers a) u.toRingEquiv
    rwa [Submonoid.map_powers] at h
  have he : e ≠ 0 := by
    have hInj : Function.Injective (algebraMap P B) :=
      Algebra.TensorProduct.includeLeft_injective (S := P) (MvPolynomial.C_injective α k)
    have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
    exact fun h => hd ((u.injective.comp hInj) (h.trans (by simp)))
  let t : S ≃ₐ[k] MvPolynomial α (LaurentLattice ι k) :=
    (Algebra.TensorProduct.congr (finiteLaurentLatticeAwayEquiv (R := k) (ι := ι))
      (AlgEquiv.refl : C ≃ₐ[k] C)).trans
      ((MvPolynomial.algebraTensorAlgEquiv k (LaurentLattice ι k)).restrictScalars k)
  let chart := IsLocalization.algEquiv (Submonoid.powers e) (Localization.Away e) S
  have hX (i : ι) : u (algebraMap P B (MvPolynomial.X i)) = MvPolynomial.X (Sum.inr i) := by
    let v := MvPolynomial.sumAlgEquiv k α ι
    apply v.injective
    change v (v.symm (MvPolynomial.algebraTensorAlgEquiv k P
      ((MvPolynomial.X i : P) ⊗ₜ[k] (1 : C)))) = v (MvPolynomial.X (Sum.inr i))
    rw [v.apply_symm_apply, MvPolynomial.algebraTensorAlgEquiv_tmul, map_one,
      Algebra.smul_def, mul_one]
    have hv := AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := k) (S₁ := α) (S₂ := ι))
      (MvPolynomial.X i)
    simpa only [v, AlgHom.comp_apply, AlgEquiv.coe_algHom, MvPolynomial.rename_X,
      IsScalarTower.toAlgHom_apply] using hv.symm
  refine ⟨e, he, ⟨(chart.restrictScalars k).trans t⟩, ?_⟩
  change u (algebraMap P B (∏ i : ι, MvPolynomial.X i)) = _
  simp only [map_prod, hX]

/-- Polynomial coordinates over a finite Laurent lattice are the localization
of a polynomial algebra at a nonzero polynomial. -/
theorem exists_polynomialAway_of_polynomialLaurent :
    ∃ (d : MvPolynomial (α ⊕ ι) k), d ≠ 0 ∧
      Nonempty (Localization.Away d ≃ₐ[k] MvPolynomial α (LaurentLattice ι k)) := by
  obtain ⟨d, hd, he, _⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator (k := k) (α := α) (ι := ι)
  exact ⟨d, hd, he⟩

end Polynomial

section Factoriality

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k R A : Type u} [Field k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Algebra k R]
  [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

/-- Once the complement of the Laurent-polynomial chart is cut out by prime
divisors, the corresponding stage remains factorial after adjoining it to
an existing factorial coordinate ring. -/
theorem uniqueFactorizationMonoid_tensor_of_laurentBigCell
    {a : A} {r m n : ℕ}
    (chart : Localization.Away a ≃ₐ[k] MvPolynomial (Fin m) (MvPolynomial (Fin n) (LaurentLattice (Fin r) k)))
    (boundary : Multiset A) (hp : ∀ b ∈ boundary, Prime b)
    (hOpen : ∀ p : A →ₐ[k] k, p boundary.prod = 0 ↔ p a = 0) :
    UniqueFactorizationMonoid (R ⊗[k] A) := by
  let L := LaurentLattice (Fin r) k
  let t := (MvPolynomial.sumAlgEquiv L (Fin m) (Fin n)).restrictScalars k
  obtain ⟨d, hd, ⟨e⟩⟩ :=
    exists_polynomialAway_of_polynomialLaurent (k := k) (α := Fin m ⊕ Fin n) (ι := Fin r)
  let c := awayAlgEquiv_of_same_vanishing hOpen
  exact uniqueFactorizationMonoid_tensor_of_bigCell boundary hp d hd
    (((c.trans chart).trans t.symm).trans e.symm)

end Factoriality

end

end EValuesFactorization
