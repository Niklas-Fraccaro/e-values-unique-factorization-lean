import EValuesFactorization.ValuationCenters

/-! The localization structure on an embedded valuation prolongation. -/

namespace EValuesFactorization

noncomputable section

set_option maxHeartbeats 1100000 in
/-- The valuation subring is a localization as an algebra over the ring
whose local ring at the center defines the valuation. -/
theorem valuationSubring_isLocalization_atCenter
    {D K : Type} [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    (W : ValuationSubring K) (j : D →+* W) (hj : W.toSubring.subtype.comp j = algebraMap D K) :
    let m := IsLocalRing.maximalIdeal W
    let q := m.comap j
    letI : q.IsPrime := m.comap_isPrime j
    letI : Algebra D W := j.toAlgebra
    ∀ [ValuationRing (Localization.AtPrime q)], IsLocalization q.primeCompl W := by
  let m := IsLocalRing.maximalIdeal W
  let q := m.comap j
  letI : q.IsPrime := m.comap_isPrime j
  let Q := Localization.AtPrime q
  letI : Algebra D W := j.toAlgebra
  letI : Algebra Q K := fractionFieldAlgebraAtPrime q
  letI : IsScalarTower D Q K := IsScalarTower.of_algebraMap_eq fun d =>
    (IsLocalization.lift_eq (M := q.primeCompl) _ d).symm
  letI : IsFractionRing Q K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl Q K
  change ∀ [ValuationRing Q], IsLocalization q.primeCompl W
  intro hQ
  letI : ValuationRing Q := hQ
  have hW : W = valuationSubringOfFractionRing Q K := valuationSubring_eq_centerLocalization W j hj
  let f : Q →+* W := (algebraMap Q K).codRestrict W.toSubring fun x => by
    rw [hW]
    exact ⟨x, rfl⟩
  have hf : Function.Injective f := fun _ _ h =>
    IsFractionRing.injective Q K (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    have hx : (x : K) ∈ valuationSubringOfFractionRing Q K := hW ▸ x.property
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, Subtype.ext ha⟩
  let e : Q ≃ₐ[D] W :=
    { RingEquiv.ofBijective f ⟨hf, hs⟩ with commutes' := fun d => Subtype.ext (by
        change algebraMap Q K (algebraMap D Q d) = (j d : K)
        rw [← IsScalarTower.algebraMap_apply D Q K]
        exact (RingHom.congr_fun hj d).symm) }
  exact IsLocalization.isLocalization_of_algEquiv q.primeCompl e

end

end EValuesFactorization
