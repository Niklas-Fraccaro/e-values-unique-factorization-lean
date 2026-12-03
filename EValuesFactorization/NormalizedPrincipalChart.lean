import EValuesFactorization.IntegralClosureChart

/-! A finite normal algebra over a principal open is the chart of the corresponding normalization. -/

noncomputable section

namespace EValuesFactorization

/-- In the function field of the enlarged principal chart, the
normalization of the original ring restricts to that chart with its exact
map from the normalization. -/
theorem exists_normalizedPrincipalChart
    {A U : Type*} [CommRing A] [CommRing U] [IsDomain U] [IsIntegrallyClosed U]
    (d : A) [Algebra A U] [Algebra (Localization.Away d) U]
    [IsScalarTower A (Localization.Away d) U] [Algebra.IsIntegral (Localization.Away d) U] :
    let L := FractionRing U
    letI ground : Algebra A L := ((algebraMap U L).comp (algebraMap A U)).toAlgebra
    letI : SMul A L := ground.toSMul
    letI : SMul U L := (inferInstance : Algebra U L).toSMul
    letI : IsScalarTower A U L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let S := integralClosure A L
    ∃ e : Localization.Away (algebraMap A S d) ≃+* U,
      ∀ a : S, e (algebraMap S (Localization.Away (algebraMap A S d)) a) =
        integralClosureToChart a := by
  let L := FractionRing U
  letI ground : Algebra A L := ((algebraMap U L).comp (algebraMap A U)).toAlgebra
  letI : SMul A L := ground.toSMul
  letI : SMul U L := (inferInstance : Algebra U L).toSMul
  letI : IsScalarTower A U L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := Localization.Away d
  letI localGround : Algebra B L := ((algebraMap U L).comp (algebraMap B U)).toAlgebra
  letI : SMul B L := localGround.toSMul
  letI : IsScalarTower B U L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap U L (algebraMap A U a) = algebraMap U L (algebraMap B U (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B U]
  let S := integralClosure A L
  letI : Algebra S U := (integralClosureToChart (A := A) (U := U) (L := L)).toRingHom.toAlgebra
  have hLoc := isLocalization_integralClosureChart (Aₘ := B) (U := U) (L := L) (Submonoid.powers d)
  letI : IsLocalization.Away (algebraMap A S d) U := by
    change IsLocalization (Submonoid.powers (algebraMap A S d)) U
    rw [← Submonoid.map_powers]
    exact hLoc
  let E := IsLocalization.algEquiv (Submonoid.powers (algebraMap A S d))
    (Localization.Away (algebraMap A S d)) U
  exact ⟨E.toRingEquiv, fun a => E.commutes a⟩

end EValuesFactorization
