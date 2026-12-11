import EValuesFactorization.ValuationCenters
import EValuesFactorization.ValuationComapLocal
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Every valuation of a field prolongs along a field extension. -/

namespace EValuesFactorization

noncomputable section

/-- A valuation ring embedded in its fraction field admits a prolongation
along an arbitrary extension of that fraction field. -/
theorem exists_valuationProlongation
    {R K L : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] (f : K →+* L) :
    ∃ W : ValuationSubring L, W.comap f = valuationSubringOfFractionRing R K := by
  let g : R →+* L := f.comp (algebraMap R K)
  obtain ⟨W, hW, hLocal⟩ := IsLocalRing.exists_factor_valuationRing g
  let U := W.comap f
  let j : R →+* U := (algebraMap R K).codRestrict U.toSubring hW
  let i := valuationComapHom W f
  letI : IsLocalHom (g.codRestrict W.toSubring hW) := hLocal
  letI : IsLocalHom j := ⟨fun a ha =>
    IsUnit.of_map (g.codRestrict W.toSubring hW) a (ha.map i)⟩
  exact ⟨W, valuationSubring_eq_of_localHom U j (RingHom.ext fun _ => rfl)⟩

end

end EValuesFactorization
