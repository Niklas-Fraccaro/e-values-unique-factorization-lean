import EValuesFactorization.BigCellLaurent
import EValuesFactorization.TensorPolynomialCoordinates
import EValuesFactorization.TripleLaurentPolynomialChart
import Mathlib.RingTheory.Localization.Algebra

/-! Polynomial and Laurent coordinates of an embedded principal big cell. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct
open scoped nonZeroDivisors

/-- A principal open described by two polynomial factors and one split torus. -/
def HasLaurentBigCell (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∃ (s : A) (_ : s ≠ 0) (l rank r : ℕ),
    Nonempty (Localization.Away s ≃ₐ[k]
      ((MvPolynomial (Fin l) k ⊗[k] AddMonoidAlgebra k (Fin rank → ℤ)) ⊗[k] MvPolynomial (Fin r) k))

/-- A coordinate isomorphism carries the principal big cell to the image of its denominator. -/
theorem HasLaurentBigCell.of_equiv
    {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (h : HasLaurentBigCell k A) (e : A ≃ₐ[k] B) : HasLaurentBigCell k B := by
  obtain ⟨s, hs, l, rank, r, ⟨u⟩⟩ := h
  have he : e s ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hs
  let e' := IsLocalization.algEquivOfAlgEquiv (Localization.Away s) (Localization.Away (e s)) e
    (show (Submonoid.powers s).map e.toMonoidHom = Submonoid.powers (e s) from
      Submonoid.map_powers e.toMonoidHom s)
  exact ⟨e s, he, l, rank, r, ⟨e'.symm.trans u⟩⟩

/-- A polynomial product with a torus lattice has the displayed Laurent cell
once it is realized as a principal localization. -/
theorem hasLaurentBigCell_of_localized_tensor
    {k A L R : Type} [Field k] [CommRing A] [Algebra k A]
    [CommRing L] [Algebra k L] [CommRing R] [Algebra k R]
    {Λ : Type} [AddCommGroup Λ] {l rank r : ℕ}
    (cL : L ≃ₐ[k] MvPolynomial (Fin l) k) (cR : R ≃ₐ[k] MvPolynomial (Fin r) k)
    (b : Basis (Fin rank) ℤ Λ) (s : A) (hs : s ≠ 0)
    (chart : Localization.Away s ≃ₐ[k] ((L ⊗[k] AddMonoidAlgebra k Λ) ⊗[k] R)) :
    HasLaurentBigCell k A := by
  let e := AddMonoidAlgebra.domCongr k k (b.repr.toAddEquiv.trans Finsupp.addEquivFunOnFinite)
  exact ⟨s, hs, l, rank, r, ⟨chart.trans (Algebra.TensorProduct.congr (Algebra.TensorProduct.congr cL e) cR)⟩⟩

/-- The chart's denominator is a product of the designated Laurent variables. -/
theorem HasLaurentBigCell.exists_polynomialLocalization
    {k A : Type} [Field k] [CommRing A] [Algebra k A] (h : HasLaurentBigCell k A) :
    ∃ (ι : Type) (_ : Fintype ι) (s : A) (_ : s ≠ 0) (d : MvPolynomial ι k),
      d ∈ laurentMonomialDenominators ι k ∧ Nonempty (Localization.Away s ≃ₐ[k] Localization.Away d) := by
  obtain ⟨s, hs, l, rank, r, ⟨c⟩⟩ := h
  let η := Fin rank
  let t := tripleLaurentPolynomialChart
    (AlgEquiv.refl : MvPolynomial (Fin l) k ≃ₐ[k] MvPolynomial (Fin l) k)
    (AlgEquiv.refl : MvPolynomial (Fin r) k ≃ₐ[k] MvPolynomial (Fin r) k) (Pi.basisFun ℤ η)
  let u := (MvPolynomial.sumAlgEquiv (LaurentLattice η k) (Fin r) (Fin l)).restrictScalars k
  obtain ⟨d, _, ⟨e⟩, hd⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
    (k := k) (α := Fin r ⊕ Fin l) (ι := η)
  have hd' : d ∈ laurentMonomialDenominators ((Fin r ⊕ Fin l) ⊕ η) k := by
    rw [hd, laurentMonomialDenominators_eq_closure]
    exact Submonoid.prod_mem _ (fun i _ => Submonoid.subset_closure (Set.mem_range_self (Sum.inr i)))
  exact ⟨_, inferInstance, s, hs, d, hd', ⟨((c.trans t).trans u.symm).trans e.symm⟩⟩

set_option maxHeartbeats 1300000 in
/-- The original algebra embeds into a Laurent polynomial algebra, and this
embedding extends to an isomorphism of their fraction fields. -/
theorem HasLaurentBigCell.exists_laurentFractionModel
    {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A] (h : HasLaurentBigCell k A) :
    ∃ (ι : Type) (_ : Fintype ι) (f : A →ₐ[k] LaurentLattice ι k),
      Function.Injective f ∧
      ∃ e : FractionRing A ≃ₐ[k] FractionRing (LaurentLattice ι k), ∀ a : A,
        e (algebraMap A (FractionRing A) a) = algebraMap (LaurentLattice ι k) (FractionRing (LaurentLattice ι k)) (f a) := by
  obtain ⟨ι, _, s, hs, d, hd, ⟨q⟩⟩ := h.exists_polynomialLocalization
  let P := MvPolynomial ι k
  let L := LaurentLattice ι k
  let Q := Localization.Away d
  let M := Submonoid.powers d
  let N := laurentMonomialDenominators ι k
  have hMN : M ≤ N := Submonoid.powers_le.mpr hd
  have hN : N ≤ P⁰ := laurentMonomialDenominators_le_nonZeroDivisors ι k
  have hM : M ≤ P⁰ := hMN.trans hN
  letI : Algebra Q L := IsLocalization.localizationAlgebraOfSubmonoidLe Q L M N hMN
  letI : IsScalarTower P Q L := IsLocalization.localization_isScalarTower_of_submonoid_le Q L M N hMN
  letI : IsScalarTower k P L := laurentLattice_scalarTower
  letI : IsScalarTower k Q L := IsScalarTower.of_algebraMap_eq fun a =>
    (IsScalarTower.algebraMap_apply k P L a).trans
      ((IsScalarTower.algebraMap_apply P Q L (algebraMap k P a)).trans
        (congrArg (algebraMap Q L) (IsScalarTower.algebraMap_apply k P Q a).symm))
  let g := IsScalarTower.toAlgHom k Q L
  let f := g.comp (q.toAlgHom.comp (IsScalarTower.toAlgHom k A (Localization.Away s)))
  let eQ := fractionEquivOfLocalModel (k := k) hM (AlgEquiv.refl : Q ≃ₐ[k] Q)
  let eL := fractionEquivOfLocalModel (k := k) hN (AlgEquiv.refl : L ≃ₐ[k] L)
  let v := eQ.symm.trans eL
  let e := (fractionEquivOfLocalModel (k := k) (powers_le_nonZeroDivisors_of_noZeroDivisors hs) q).trans v
  have hv (z : Q) : v (algebraMap Q (FractionRing Q) z) = algebraMap L (FractionRing L) (g z) := by
    suffices he : v.toRingHom.comp (algebraMap Q (FractionRing Q)) = (algebraMap L (FractionRing L)).comp g.toRingHom from
      RingHom.congr_fun he z
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro p
    change v (algebraMap Q (FractionRing Q) (algebraMap P Q p)) =
      algebraMap L (FractionRing L) (algebraMap Q L (algebraMap P Q p))
    have hQ : eQ (algebraMap P (FractionRing P) p) = algebraMap Q (FractionRing Q) (algebraMap P Q p) :=
      fractionEquivOfLocalModel_apply hM (AlgEquiv.refl : Q ≃ₐ[k] Q) p
    rw [← IsScalarTower.algebraMap_apply P Q L p, ← hQ]
    change eL (eQ.symm (eQ (algebraMap P (FractionRing P) p))) = _
    rw [eQ.symm_apply_apply]
    exact fractionEquivOfLocalModel_apply hN (AlgEquiv.refl : L ≃ₐ[k] L) p
  have hEval (a : A) : e (algebraMap A (FractionRing A) a) = algebraMap L (FractionRing L) (f a) := by
    change v (fractionEquivOfLocalModel (powers_le_nonZeroDivisors_of_noZeroDivisors hs) q
      (algebraMap A (FractionRing A) a)) = _
    rw [fractionEquivOfLocalModel_apply, hv]
    rfl
  refine ⟨ι, inferInstance, f, ?_, e, hEval⟩
  intro a b hab
  apply (IsFractionRing.injective A (FractionRing A))
  apply e.injective
  rw [hEval, hEval, hab]

end

end EValuesFactorization
