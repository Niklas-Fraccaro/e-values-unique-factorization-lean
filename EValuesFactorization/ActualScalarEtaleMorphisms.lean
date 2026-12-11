import EValuesFactorization.ActualValueStageTower
import EValuesFactorization.EtaleScalarMorphisms
import EValuesFactorization.GeometricUnits
import EValuesFactorization.ScalarLocalizationStageFactorial

/-! Full faithfulness of the scalar model construction on the actual scalar localizations. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

section ScalarLocalization

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

variable {k B C E : Type} [Field k] [IsAlgClosed k]
  [CommRing B] [IsDomain B] [CommRing C] [CommRing E] [IsDomain E] [Algebra B E]
  [Algebra k B] [Algebra k C]

set_option maxHeartbeats 950000 in
/-- Scalar extension to a localization model with geometrically integral coordinates
is fully faithful on the finite étale scalar algebras. -/
theorem scalarLocalization_scalarModels_fullyFaithful
    (e : B ⊗[k] C ≃ₐ[B] E) (ε : C →ₐ[k] k) :
    let K := FractionRing B
    let S := Localization (scalarDenominators (algebraMap B E))
    letI : Algebra K S := (scalarFieldMap (algebraMap B E)).toAlgebra
    ∀ (T T' : Type) [CommRing T] [CommRing T'] [Algebra K T] [Algebra K T']
      [Module.Finite K T] [Algebra.Etale K T'],
      Function.Bijective (fun g : T →ₐ[K] T' =>
        Algebra.TensorProduct.map (AlgHom.id S S) g : (T →ₐ[K] T') →
          (S ⊗[K] T) →ₐ[S] (S ⊗[K] T')) := by
  let K := FractionRing B
  let S := Localization (scalarDenominators (algebraMap B E))
  letI : Algebra K S := (scalarFieldMap (algebraMap B E)).toAlgebra
  let j : C →ₐ[k] B ⊗[k] C := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap k B).injective
  letI : IsDomain C := Function.Injective.isDomain (e.toRingEquiv.toRingHom.comp j.toRingHom)
    (e.injective.comp hj)
  let eS : S ≃ₐ[K] K ⊗[k] C := scalarLocalizationTensorAlgEquiv e
  let Ω := AlgebraicClosure K
  letI : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t₁ := Algebra.TensorProduct.congr eS (AlgEquiv.refl : Ω ≃ₐ[K] Ω)
  let t₂ := Algebra.TensorProduct.comm K (K ⊗[k] C) Ω
  let t₃ := Algebra.TensorProduct.cancelBaseChange k K Ω Ω C
  let t : (S ⊗[K] Ω) ≃+* (Ω ⊗[k] C) := ((t₁.trans t₂).toRingEquiv.trans t₃.toRingEquiv)
  letI : IsDomain (Ω ⊗[k] C) := tensorProduct_isDomain_of_isAlgClosed
  letI : IsDomain (S ⊗[K] Ω) := Function.Injective.isDomain t.toRingHom t.injective
  let r : S →ₐ[K] K := (Algebra.TensorProduct.rid k K K).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K K) ε).comp eS.toAlgHom)
  exact fun T T' => scalarTensor_algHom_bijective (B := T) (C := T') r

end ScalarLocalization

private def tensorAugmentation {k P C : Type} [Field k] [CommRing P] [CommRing C]
    [Algebra k P] [Algebra k C] (p : P →ₐ[k] k) (c : C →ₐ[k] k) :
    P ⊗[k] C →ₐ[k] k :=
  (Algebra.TensorProduct.lid k k).toAlgHom.comp (Algebra.TensorProduct.map p c)

local notation "k₀" => WideE.AlgebraicComplex

local instance scalarEtaleField : Field k₀ := inferInstance
local instance scalarEtaleClosed : IsAlgClosed k₀ := StrictEUnit.stage17_algebraicTaylorField_isAlgClosed
local instance scalarEtaleCoefficients : Algebra k₀ exponentialAlgebra := exponentialAlgebra.algebra

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1450000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The scalar extension functor is fully faithful on the literal scalar localization
of either actual value ring. -/
theorem HasActualValueStageTower.scalarModels_fullyFaithful
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} (h : HasActualValueStageTower E hB) :
    let K := FractionRing exponentialAlgebra
    let i := (Subalgebra.inclusion hB).toRingHom
    let S := Localization (scalarDenominators i)
    letI : Algebra K S := (scalarFieldMap i).toAlgebra
    ∀ (T T' : Type) [CommRing T] [CommRing T'] [Algebra K T] [Algebra K T']
      [Module.Finite K T] [Algebra.Etale K T'],
      Function.Bijective (fun g : T →ₐ[K] T' =>
        Algebra.TensorProduct.map (AlgHom.id S S) g : (T →ₐ[K] T') →
          (S ⊗[K] T) →ₐ[S] (S ⊗[K] T')) := by
  letI : Algebra exponentialAlgebra E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, _⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let P := MvPolynomial (Fin V.initialDimension ⊕ V.furtherVariables) k₀
  let C := P ⊗[k₀] V.semisimple
  let ε : C →ₐ[k₀] k₀ := tensorAugmentation
    (MvPolynomial.aeval (fun _ : Fin V.initialDimension ⊕ V.furtherVariables => (0 : k₀)))
    V.semisimpleAugmentation
  exact scalarLocalization_scalarModels_fullyFaithful (C := C) V.chart ε

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The literal scalar localization has a coefficient model whose units stay
constant after every extension of the algebraically closed ground field. -/
theorem HasActualValueStageTower.exists_scalarModel_with_geometricConstantUnits
    {E : Subalgebra k₀ ℂ} {hB : exponentialAlgebra ≤ E} (h : HasActualValueStageTower E hB)
    (hUnits : ∀ u : Eˣ, ∃ b : exponentialAlgebra, Subalgebra.inclusion hB b = (u : E)) :
    let K := FractionRing exponentialAlgebra
    let i := (Subalgebra.inclusion hB).toRingHom
    let S := Localization (scalarDenominators i)
    letI : Algebra K S := (scalarFieldMap i).toAlgebra
    ∃ (C : Type) (hC : CommRing C),
      letI : CommRing C := hC
      ∃ (hAlg : Algebra k₀ C),
        letI : Algebra k₀ C := hAlg
        Nonempty (S ≃ₐ[K] K ⊗[k₀] C) ∧
        (∀ (Ω : Type) [Field Ω] [Algebra k₀ Ω] (u : (Ω ⊗[k₀] C)ˣ),
          ∃ a : Ω, algebraMap Ω (Ω ⊗[k₀] C) a = (u : Ω ⊗[k₀] C)) := by
  letI : Algebra exponentialAlgebra E := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower k₀ exponentialAlgebra E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨_, _, V, _⟩ := h
  letI := V.semisimpleRing
  letI := V.semisimpleAlgebra
  let P := MvPolynomial (Fin V.initialDimension ⊕ V.furtherVariables) k₀
  let C := P ⊗[k₀] V.semisimple
  let ε : C →ₐ[k₀] k₀ := tensorAugmentation
    (MvPolynomial.aeval (fun _ : Fin V.initialDimension ⊕ V.furtherVariables => (0 : k₀)))
    V.semisimpleAugmentation
  have hC : ∀ u : Cˣ, ∃ a : k₀, algebraMap k₀ C a = (u : C) :=
    constantUnits_of_tensorModel V.chart ε hUnits
  exact ⟨C, inferInstance, inferInstance, ⟨scalarLocalizationTensorAlgEquiv V.chart⟩,
    fun Ω => constantUnits_tensor_of_constantUnits (A := Ω) ε hC⟩

end

end EValuesFactorization
