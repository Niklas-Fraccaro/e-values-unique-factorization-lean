import EValuesFactorization.EtaleBigCellSplitting

/-! Principal polynomial–Laurent charts for finite tensor products. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

/-- In the finite tensor of the polynomial charts, only the torus coordinates
are inverted. -/
private theorem productTorusDenominator_rename
    {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] (l r : ι → ℕ) :
    let σ := fun i => Fin (l i) ⊕ Fin (r i)
    let α := Σ i, Fin (l i)
    let β := Σ i, Fin (r i)
    let eβ := Fintype.equivFin β
    let e := (Equiv.sigmaSumDistrib (fun i => Fin (l i)) (fun i => Fin (r i))).trans
      (Equiv.sumCongr (Fintype.equivFin α) eβ)
    let φ := (finiteTensorMvPolynomialEquiv (k := k) σ).trans (MvPolynomial.renameEquiv k e)
    φ (finiteTensorDenominatorProduct (k := k)
      (fun i => ∏ j : Fin (r i), (MvPolynomial.X (Sum.inr j) : MvPolynomial (σ i) k))) =
      ∏ j : Fin (Fintype.card β), MvPolynomial.X (Sum.inr j) := by
  intro σ α β eβ e φ
  change (MvPolynomial.renameEquiv k e)
    (finiteTensorMvPolynomialEquiv (k := k) σ
      (∏ i, PiTensorProduct.singleAlgHom (R := k) (A := fun i => MvPolynomial (σ i) k) i
        (∏ j : Fin (r i), MvPolynomial.X (Sum.inr j)))) = _
  simp only [map_prod, finiteTensorMvPolynomialEquiv_single, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X]
  rw [← Fintype.prod_sigma' (fun i (j : Fin (r i)) => MvPolynomial.X (e ⟨i, Sum.inr j⟩))]
  exact eβ.prod_comp (fun j => MvPolynomial.X (Sum.inr j))

set_option maxHeartbeats 1300000 in
/-- The principal big cells of a finite family give a principal mixed chart
in the original tensor product, including for the empty family. -/
theorem exists_mixedChart_finiteTensor
    {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (h : ∀ i, HasLaurentBigCell k (A i)) :
    ∃ (s : ⨂[k] i, A i) (_ : s ≠ 0) (r n : ℕ),
      Nonempty (Localization.Away s ≃ₐ[k] MvPolynomial (Fin n) (LaurentLattice (Fin r) k)) := by
  classical
  choose s hs r l hChart using fun i => (h i).exists_mixedChart
  let σ := fun i => Fin (l i) ⊕ Fin (r i)
  let P := fun i => MvPolynomial (σ i) k
  let d : ∀ i, P i := fun i => ∏ j : Fin (r i), MvPolynomial.X (Sum.inr j)
  have hP (i : ι) : Nonempty (Localization.Away (d i) ≃ₐ[k]
      MvPolynomial (Fin (l i)) (LaurentLattice (Fin (r i)) k)) := by
    obtain ⟨a, _, he, ha⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
      (k := k) (α := Fin (l i)) (ι := Fin (r i))
    subst a
    exact he
  let e := fun i => (hChart i).some.trans (hP i).some.symm
  let s₀ := finiteTensorDenominatorProduct (k := k) s
  let d₀ := finiteTensorDenominatorProduct (k := k) d
  let S := Localization.Away s₀
  let D := Localization.Away d₀
  let u : S ≃ₐ[k] D := (finiteTensorPrincipalLocalizationEquiv
    (B := fun i => Localization.Away (s i)) s).trans
      ((finiteTensorCongr e).trans
        (finiteTensorPrincipalLocalizationEquiv (B := fun i => Localization.Away (d i)) d).symm)
  let α := Σ i, Fin (l i)
  let β := Σ i, Fin (r i)
  let n₀ := Fintype.card α
  let r₀ := Fintype.card β
  let ρ := (Equiv.sigmaSumDistrib (fun i => Fin (l i)) (fun i => Fin (r i))).trans
    (Equiv.sumCongr (Fintype.equivFin α) (Fintype.equivFin β))
  let φ := (finiteTensorMvPolynomialEquiv (k := k) σ).trans (MvPolynomial.renameEquiv k ρ)
  obtain ⟨a, _, ⟨v⟩, ha⟩ := exists_polynomialAway_of_polynomialLaurent_with_denominator
    (k := k) (α := Fin n₀) (ι := Fin r₀)
  have hd : φ d₀ = a := (productTorusDenominator_rename (k := k) l r).trans ha.symm
  let w := IsLocalization.algEquivOfAlgEquiv D (Localization.Away a) φ
    (show (Submonoid.powers d₀).map φ.toMonoidHom = Submonoid.powers a from by
      rw [Submonoid.map_powers, show φ.toMonoidHom d₀ = a from hd])
  let f := u.trans (w.trans v)
  letI : Nontrivial S := domain_nontrivial f.toRingHom (map_zero f) (map_one f)
  have h₀ : s₀ ≠ 0 := by
    intro hzero
    have hu := IsLocalization.Away.algebraMap_isUnit (S := S) s₀
    have hmap := congrArg (algebraMap (⨂[k] i, A i) S) hzero
    rw [map_zero] at hmap
    rw [hmap] at hu
    exact not_isUnit_zero hu
  exact ⟨s₀, h₀, r₀, n₀, ⟨f⟩⟩

end

end EValuesFactorization
