import EValuesFactorization.NormalizationBigCell

/-! The integral closure maps canonically to an integral normal chart in the same field. -/

noncomputable section

namespace EValuesFactorization

variable {A U L : Type*} [CommRing A] [CommRing U] [Field L]
  [Algebra A U] [Algebra A L] [Algebra U L] [IsScalarTower A U L]
  [IsIntegrallyClosed U] [IsFractionRing U L]

/-- Every element integral over the original ring is integral over the chart
and belongs to it because the chart is normal. -/
def integralClosureToChart : integralClosure A L →ₐ[A] U := by
  let j := IsScalarTower.toAlgHom A U L
  let e := AlgEquiv.ofInjective j (IsFractionRing.injective U L)
  let f := (Subalgebra.val (integralClosure A L)).codRestrict j.range fun x => by
    have hx : IsIntegral A x.val := x.property
    have hu : IsIntegral U x.val := hx.tower_top
    exact IsIntegrallyClosed.algebraMap_eq_of_integral hu
  exact e.symm.toAlgHom.comp f

theorem algebraMap_integralClosureToChart (x : integralClosure A L) :
    algebraMap U L (integralClosureToChart x) = x.val := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom A U L) (IsFractionRing.injective U L)
  have hx : IsIntegral A x.val := x.property
  have hu : IsIntegral U x.val := hx.tower_top
  let y : (IsScalarTower.toAlgHom A U L).range :=
    ⟨x.val, IsIntegrallyClosed.algebraMap_eq_of_integral hu⟩
  exact congrArg Subtype.val (e.apply_symm_apply y)

variable {Aₘ : Type*} [CommRing Aₘ] [Algebra A Aₘ] [Algebra Aₘ U] [Algebra Aₘ L]
  [IsScalarTower A Aₘ U] [IsScalarTower A Aₘ L] [IsScalarTower Aₘ U L] [Algebra.IsIntegral Aₘ U]

/-- The chart over the localized lower ring is the corresponding principal
open of the integral closure of the lower ring. -/
theorem isLocalization_integralClosureChart (M : Submonoid A) [IsLocalization M Aₘ] :
    letI : Algebra (integralClosure A L) U := integralClosureToChart.toRingHom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) M) U := by
  let j : integralClosure A L →ₐ[A] U := integralClosureToChart
  letI : Algebra (integralClosure A L) U := j.toRingHom.toAlgebra
  letI : IsScalarTower A (integralClosure A L) U := IsScalarTower.of_algHom j
  letI : IsScalarTower (integralClosure A L) U L :=
    IsScalarTower.of_algebraMap_eq fun x => (algebraMap_integralClosureToChart x).symm
  exact isLocalization_of_normal_integralChart (Aₘ := Aₘ) (L := L) M

end EValuesFactorization
