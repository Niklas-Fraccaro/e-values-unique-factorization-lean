import EValuesFactorization.EtaleMixedSplit
import EValuesFactorization.LaurentBigCellWitness

/-! Splitting a finite étale algebra over a principal Laurent big cell. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- The principal big cell has a single affine block over its Laurent lattice. -/
theorem HasLaurentBigCell.exists_mixedChart
    {k A : Type} [Field k] [CommRing A] [Algebra k A] (h : HasLaurentBigCell k A) :
    ∃ (s : A) (_ : s ≠ 0) (r n : ℕ),
      Nonempty (Localization.Away s ≃ₐ[k] MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) := by
  obtain ⟨s, hs, a, r, b, ⟨e⟩⟩ := h
  let R := LaurentLattice (Fin r) k
  let u := tripleLaurentPolynomialChart
    (AlgEquiv.refl : MvPolynomial (Fin a) k ≃ₐ[k] MvPolynomial (Fin a) k)
    (AlgEquiv.refl : MvPolynomial (Fin b) k ≃ₐ[k] MvPolynomial (Fin b) k) (Pi.basisFun ℤ (Fin r))
  let v := (MvPolynomial.sumAlgEquiv R (Fin b) (Fin a)).symm.restrictScalars k
  let w := (MvPolynomial.renameEquiv R (Fintype.equivFin (Fin b ⊕ Fin a))).restrictScalars k
  exact ⟨s, hs, r, Fintype.card (Fin b ⊕ Fin a), ⟨e.trans (u.trans (v.trans w))⟩⟩

/-- A single affine block over a Laurent lattice gives a big-cell witness
with an empty first polynomial block. -/
theorem hasLaurentBigCell_of_mixedChart
    {k A : Type} [Field k] [CommRing A] [Algebra k A] {s : A} (hs : s ≠ 0) {r n : ℕ}
    (e : Localization.Away s ≃ₐ[k] MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) :
    HasLaurentBigCell k A := by
  let R := LaurentLattice (Fin r) k
  let u := tripleLaurentPolynomialChart
    (AlgEquiv.refl : MvPolynomial (Fin 0) k ≃ₐ[k] MvPolynomial (Fin 0) k)
    (AlgEquiv.refl : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k) (Pi.basisFun ℤ (Fin r))
  let v := (MvPolynomial.mapAlgEquiv (σ := Fin n) (MvPolynomial.isEmptyAlgEquiv R (Fin 0))).restrictScalars k
  exact ⟨s, hs, 0, r, n, ⟨e.trans (v.symm.trans u.symm)⟩⟩

set_option maxHeartbeats 1300000 in
/-- On the original principal open, a finite étale algebra splits after
the power map in its Laurent coordinates. -/
theorem HasLaurentBigCell.exists_powerSplit
    {k A D : Type} [Field k] [CharZero k] [IsAlgClosed k] [Countable k]
    [CommRing A] [Algebra k A] [CommRing D] [Algebra A D] [Module.Finite A D]
    [Algebra.Etale A D] (h : HasLaurentBigCell k A) :
    ∃ (s : A) (_ : s ≠ 0) (r n : ℕ),
      let R := LaurentLattice (Fin r) k
      let P := MvPolynomial (Fin n) R
      ∃ (e : Localization.Away s ≃ₐ[k] P) (m : Fin r → ℕ) (_ : ∀ i, 0 < m i) (q : ℕ),
        letI : Algebra A P := (e.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away s))).toAlgebra
        let U := LaurentLatticePowerExtension k r m ⊗[R] P
        letI : Algebra P U := Algebra.TensorProduct.rightAlgebra
        letI : Algebra A U := ((algebraMap P U).comp (algebraMap A P)).toAlgebra
        Nonempty (U ⊗[A] D ≃ₐ[U] (Fin q → U)) := by
  obtain ⟨s, hs, r, n, ⟨e⟩⟩ := h.exists_mixedChart
  let R := LaurentLattice (Fin r) k
  let P := MvPolynomial (Fin n) R
  letI : Algebra A P := (e.toRingEquiv.toRingHom.comp (algebraMap A (Localization.Away s))).toAlgebra
  let D' := P ⊗[A] D
  letI : CommRing D' := Algebra.TensorProduct.instCommRing
  letI : Algebra P D' := Algebra.TensorProduct.leftAlgebra
  obtain ⟨m, hm, q, he⟩ := finiteEtale_affineLaurent_split_by_powers (k := k) r n D'
  let U := LaurentLatticePowerExtension k r m ⊗[R] P
  letI : CommRing U := Algebra.TensorProduct.instCommRing
  letI : Algebra P U := Algebra.TensorProduct.rightAlgebra
  letI : Algebra A U := ((algebraMap P U).comp (algebraMap A P)).toAlgebra
  letI : IsScalarTower A P U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change Nonempty (U ⊗[P] D' ≃ₐ[U] (Fin q → U)) at he
  obtain ⟨f⟩ := he
  exact ⟨s, hs, r, n, e, m, hm, q, ⟨(Algebra.TensorProduct.cancelBaseChange A P U U D).symm.trans f⟩⟩

end

end EValuesFactorization
