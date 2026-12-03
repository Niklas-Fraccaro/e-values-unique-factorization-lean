import EValuesFactorization.BigCellTranslationCover
import EValuesFactorization.ExtendedBigCellFractionUniqueness
import EValuesFactorization.PolynomialPrincipalChartCover

/-! The identity of the enlarged big cell marks the affine normalization.
Regular translates of the identity chart provide the normality needed for
descending its group law. -/

noncomputable section

open Function WideE
open scoped TensorProduct

namespace EValuesFactorization

variable {k H A B D C S : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  [CommRing D] [HopfAlgebra k D] [CommRing C] [HopfAlgebra k C] [CommRing S] [Algebra k S]

/-- The distinguished point of the enlarged chart is the product of its
three factor identities. -/
def enlargedBigCellIdentity (b : S →ₐ[k] ((A ⊗[k] D) ⊗[k] C)) : S →ₐ[k] k :=
  (tripleChartPoint (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k D)
    (Bialgebra.counitAlgHom k C)).comp b

set_option maxHeartbeats 1300000 in
/-- The product of the three factor identities gives a marked point over
the identity of the lower group. -/
theorem enlargedBigCellIdentity_comp
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πR : H →ₐc[k] C)
    (i : B →ₐc[k] D) (j : H →ₐ[k] S) (b : S →ₐ[k] ((A ⊗[k] D) ⊗[k] C))
    (hb : b.comp j =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
        (AlgHom.id k C)).comp (tripleHopfProduct πL πD πR)) :
    (enlargedBigCellIdentity b).comp j = Bialgebra.counitAlgHom k H := by
  let l := Bialgebra.counitAlgHom k A
  let m := Bialgebra.counitAlgHom k D
  let r := Bialgebra.counitAlgHom k C
  change ((tripleChartPoint l m r).comp b).comp j = _
  rw [AlgHom.comp_assoc, hb, ← AlgHom.comp_assoc, tripleChartPoint_comp_middle,
    tripleChartPoint_comp_tripleHopfProduct]
  have hl : l.comp (πL : H →ₐ[k] A) = Bialgebra.counitAlgHom k H := BialgHomClass.counitAlgHom_comp πL
  have hm : m.comp (i : B →ₐ[k] D) = Bialgebra.counitAlgHom k B := BialgHomClass.counitAlgHom_comp i
  have hD : (Bialgebra.counitAlgHom k B).comp (πD : H →ₐ[k] B) = Bialgebra.counitAlgHom k H :=
    BialgHomClass.counitAlgHom_comp πD
  have hr : r.comp (πR : H →ₐ[k] C) = Bialgebra.counitAlgHom k H := BialgHomClass.counitAlgHom_comp πR
  rw [hl, hm, hD, hr]
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  change (1 : H →ₐ[k] k) * (1 * 1) = 1
  rw [one_mul, one_mul]

/-- The enlarged affine chart marks a point over the original identity. -/
theorem exists_identityPoint_of_enlargedBigCell
    (πL : H →ₐc[k] A) (πD : H →ₐc[k] B) (πR : H →ₐc[k] C)
    (i : B →ₐc[k] D) (j : H →ₐ[k] S) (b : S →ₐ[k] ((A ⊗[k] D) ⊗[k] C))
    (hb : b.comp j =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id k A) (i : B →ₐ[k] D))
        (AlgHom.id k C)).comp (tripleHopfProduct πL πD πR)) :
    ∃ e : S →ₐ[k] k, e.comp j = Bialgebra.counitAlgHom k H :=
  ⟨enlargedBigCellIdentity b, enlargedBigCellIdentity_comp πL πD πR i j b hb⟩

set_option maxHeartbeats 1650000 in
/-- Normality of the geometric group and of its square follows from the
translated copies of the original polynomial principal chart. -/
theorem coverNormality_of_polynomialBigCell_and_liftedTranslations
    {Ω : Type*} [Field Ω] [Algebra k Ω] {σ : Type*} [IsDomain S]
    (j : H →ₐ[k] S) (hj : Injective j)
    (d : H) (hd : Bialgebra.counitAlgHom k H d ≠ 0)
    (f : MvPolynomial σ k) (hf : f ≠ 0)
    (chart : Localization.Away (j d) ≃ₐ[k] Localization.Away f)
    (lift : ∀ p : H →ₐ[k] k, ∃ E : S ≃ₐ[k] S,
      E.toAlgHom.comp j = j.comp (hopfTranslation p).toAlgHom) :
    IsIntegrallyClosed (Ω ⊗[k] S) ∧ IsIntegrallyClosed (S ⊗[k] S) := by
  let s := Set.range fun p : H →ₐ[k] k => j (hopfTranslation p d)
  have hs : Ideal.span s = ⊤ := by
    have h := congrArg (Ideal.map j.toRingHom) (span_hopfTranslation_eq_top d hd)
    simpa only [s, Ideal.map_span, Ideal.map_top, ← Set.range_comp] using h
  have hd₀ : d ≠ 0 := by
    intro h
    exact hd (by rw [h, map_zero])
  have hs₀ : ∀ a ∈ s, a ≠ 0 := by
    rintro a ⟨p, rfl⟩
    exact fun h => hd₀ ((hopfTranslation p).injective ((hj (h.trans (map_zero j).symm)).trans
      (map_zero (hopfTranslation p)).symm))
  have hChart : ∀ a ∈ s, Nonempty (Localization.Away a ≃ₐ[k] Localization.Away f) := by
    rintro a ⟨p, rfl⟩
    obtain ⟨E, hE⟩ := lift p
    have hE₀ := AlgHom.congr_fun hE d
    let c := IsLocalization.algEquivOfAlgEquiv
      (M := Submonoid.powers (j d)) (T := Submonoid.powers (j (hopfTranslation p d)))
      (Localization.Away (j d)) (Localization.Away (j (hopfTranslation p d))) E
      (by rw [Submonoid.map_powers]; exact congrArg Submonoid.powers hE₀)
    exact ⟨c.symm.trans chart⟩
  exact ⟨isIntegrallyClosed_scalarExtension_of_polynomialCharts s hs hs₀ f hf hChart,
    isIntegrallyClosed_square_of_polynomialCharts s hs hs₀ f hf hChart⟩

end EValuesFactorization
