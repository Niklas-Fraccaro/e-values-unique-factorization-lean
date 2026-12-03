import EValuesFactorization.IntegralDominantMap

/-! A dominant rational map on an integral chart extends to its rational function field. -/

noncomputable section

namespace EValuesFactorization

variable {k A S K L : Type*} [CommRing k] [CommRing A] [CommRing S] [IsDomain S]
  [Field K] [Field L] [Algebra A S] [Algebra.IsIntegral A S]
  [Algebra k S] [Algebra k K] [Algebra k L] [Algebra S K] [IsScalarTower k S K]
  [IsFractionRing S K]

/-- A lift on the integral chart extends uniquely to the function field
when its restriction to the lower chart is dominant. -/
def integralChartFractionMap (f : S →ₐ[k] L)
    (hf : Function.Injective (f.toRingHom.comp (algebraMap A S))) : K →ₐ[k] L :=
  IsFractionRing.liftAlgHom (ringHom_injective_of_integral_of_base_injective f.toRingHom hf)

@[simp] theorem integralChartFractionMap_algebraMap (f : S →ₐ[k] L)
    (hf : Function.Injective (f.toRingHom.comp (algebraMap A S))) (a : S) :
    integralChartFractionMap f hf (algebraMap S K a) = f a :=
  IsFractionRing.lift_algebraMap
    (ringHom_injective_of_integral_of_base_injective f.toRingHom hf) a

end EValuesFactorization
