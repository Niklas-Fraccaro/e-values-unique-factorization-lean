import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Localization.FractionRing

namespace EValuesFactorization

noncomputable section

attribute [local instance 4000] Algebra.toSMul Algebra.toModule

private theorem adjoin_eq_top_iff_of_algebraMap_range_eq
    {F G L : Type} [Field F] [Field G] [Field L] [Algebra F L] [Algebra G L]
    (h : Set.range (algebraMap F L) = Set.range (algebraMap G L)) (s : Set L) :
    IntermediateField.adjoin F s = ⊤ ↔ IntermediateField.adjoin G s = ⊤ := by
  have he : (IntermediateField.adjoin F s).toSubfield = (IntermediateField.adjoin G s).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, h]
  have hF : IntermediateField.adjoin F s = ⊤ ↔
      (IntermediateField.adjoin F s).toSubfield = (⊤ : Subfield L) :=
    IntermediateField.toSubfield_injective.eq_iff.symm
  have hG : IntermediateField.adjoin G s = ⊤ ↔
      (IntermediateField.adjoin G s).toSubfield = (⊤ : Subfield L) :=
    IntermediateField.toSubfield_injective.eq_iff.symm
  exact hF.trans ((congrArg (· = (⊤ : Subfield L)) he).to_iff.trans hG.symm)

private theorem scalarCompositum_iff_unramified_of_algEquiv
    {K R F G L : Type} [Field K] [CommRing R] [Field F] [Field G] [Field L]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F]
    [Algebra R G] [Algebra K G] [IsScalarTower K R G]
    [Algebra F L] [FiniteDimensional F L]
    (w : G ≃ₐ[R] F)
    (hLocal :
      ∀ (L' : Type) [Field L'] [Algebra G L'] [FiniteDimensional G L'],
        letI : Algebra R L' := ((algebraMap G L').comp (algebraMap R G)).toAlgebra
        letI : Algebra K L' := ((algebraMap G L').comp (algebraMap K G)).toAlgebra
        (∀ Q : PrimeSpectrum (integralClosure R L'), Q.asIdeal.height = 1 →
          Algebra.IsUnramifiedAt R Q.asIdeal) ↔
          FiniteDimensional K (algebraicClosure K L') ∧
          IntermediateField.adjoin G (algebraicClosure K L' : Set L') = ⊤) :
    letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
    letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    (∀ Q : PrimeSpectrum (integralClosure R L), Q.asIdeal.height = 1 →
      Algebra.IsUnramifiedAt R Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  letI : Algebra G F := w.toRingEquiv.toRingHom.toAlgebra
  letI : Algebra G L := ((algebraMap F L).comp (algebraMap G F)).toAlgebra
  letI : IsScalarTower G F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.Finite G F := Module.Finite.of_surjective (Algebra.linearMap G F) w.surjective
  letI : Module.Finite G L := Module.Finite.trans F L
  letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
  letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have hRL : ((algebraMap G L).comp (algebraMap R G)).toAlgebra = (inferInstance : Algebra R L) := by
    apply Algebra.algebra_ext
    intro a
    change (algebraMap F L) (w (algebraMap R G a)) = (algebraMap F L) (algebraMap R F a)
    exact congrArg (algebraMap F L) (w.commutes a)
  have hKL : ((algebraMap G L).comp (algebraMap K G)).toAlgebra = (inferInstance : Algebra K L) := by
    apply Algebra.algebra_ext
    intro a
    change (algebraMap F L) (w (algebraMap K G a)) = (algebraMap F L) (algebraMap K F a)
    exact congrArg (algebraMap F L) ((w.restrictScalars K).commutes a)
  have hRange : Set.range (algebraMap G L) = Set.range (algebraMap F L) := by
    change Set.range ((algebraMap F L).comp w.toRingEquiv.toRingHom) = Set.range (algebraMap F L)
    exact w.surjective.range_comp (algebraMap F L)
  let criterion (aR : Algebra R L) (aK : Algebra K L) : Prop :=
    letI := aR
    letI := aK
    (∀ Q : PrimeSpectrum (integralClosure R L), Q.asIdeal.height = 1 →
      Algebra.IsUnramifiedAt R Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin G (algebraicClosure K L : Set L) = ⊤
  have h : (∀ Q : PrimeSpectrum (integralClosure R L), Q.asIdeal.height = 1 →
      Algebra.IsUnramifiedAt R Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin G (algebraicClosure K L : Set L) = ⊤ :=
    Eq.mp (congrArg₂ criterion hRL hKL) (hLocal L)
  have hAdjoin := adjoin_eq_top_iff_of_algebraMap_range_eq hRange (algebraicClosure K L : Set L)
  exact h.trans ⟨fun ⟨hFin, hTop⟩ => ⟨hFin, hAdjoin.mp hTop⟩,
    fun ⟨hFin, hTop⟩ => ⟨hFin, hAdjoin.mpr hTop⟩⟩

/-- The scalar-compositum criterion is independent of the chosen fraction-field model. -/
theorem scalarCompositum_iff_unramified_of_isFractionRing
    {K R F L : Type} [Field K] [CommRing R] [IsDomain R] [Field F] [Field L]
    [Algebra K R] [Algebra R F] [Algebra K F] [IsScalarTower K R F] [IsFractionRing R F]
    [Algebra F L] [FiniteDimensional F L]
    (hLocal :
      let G := FractionRing R
      letI : Algebra K G := ((algebraMap R G).comp (algebraMap K R)).toAlgebra
      ∀ (L' : Type) [Field L'] [Algebra G L'] [FiniteDimensional G L'],
        letI : Algebra R L' := ((algebraMap G L').comp (algebraMap R G)).toAlgebra
        letI : Algebra K L' := ((algebraMap G L').comp (algebraMap K G)).toAlgebra
        (∀ Q : PrimeSpectrum (integralClosure R L'), Q.asIdeal.height = 1 →
          Algebra.IsUnramifiedAt R Q.asIdeal) ↔
          FiniteDimensional K (algebraicClosure K L') ∧
          IntermediateField.adjoin G (algebraicClosure K L' : Set L') = ⊤) :
    letI : Algebra R L := ((algebraMap F L).comp (algebraMap R F)).toAlgebra
    letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    (∀ Q : PrimeSpectrum (integralClosure R L), Q.asIdeal.height = 1 →
      Algebra.IsUnramifiedAt R Q.asIdeal) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin F (algebraicClosure K L : Set L) = ⊤ := by
  let G := FractionRing R
  letI : Algebra K G := ((algebraMap R G).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact scalarCompositum_iff_unramified_of_algEquiv (L := L) (FractionRing.algEquiv R F) hLocal

end

end EValuesFactorization
