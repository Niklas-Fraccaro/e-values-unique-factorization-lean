import EValuesFactorization.NormalPolynomialCharts
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.RingHom.Locally

/-! Normality of base changes along localizations of flat stage maps. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

/-- A flat right factor and an injective scalar map into the left domain allow an
injective enlargement on the right, even when the left domain may have torsion-free nonflat modules. -/
theorem tensor_map_right_injective_of_flat {A B C N : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [CommRing C] [CommRing N] [IsDomain N]
    [Algebra A B] [Algebra A C] [Algebra A N] [Module.Flat A B]
    (hN : Function.Injective (algebraMap A N)) (f : B →ₐ[A] C) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id A N) f) := by
  let K := FractionRing A
  let L := FractionRing N
  let aL : Algebra A L := ((algebraMap N L).comp (algebraMap A N)).toAlgebra
  letI := aL
  letI : SMul A L := aL.toSMul
  letI : SMul N L := (inferInstance : Algebra N L).toSMul
  letI : Module A L := aL.toModule
  letI : Module N L := (inferInstance : Algebra N L).toModule
  letI : IsScalarTower A N L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hL : Function.Injective (algebraMap A L) := (IsFractionRing.injective N L).comp hN
  letI : Algebra K L := (IsFractionRing.lift (K := K) hL).toAlgebra
  letI : SMul K L := (inferInstance : Algebra K L).toSMul
  letI : Module K L := (inferInstance : Algebra K L).toModule
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := K) hL x).symm
  letI : IsScalarTower A A L := ⟨fun a b z => by
    change aL.algebraMap (a * b) * z = aL.algebraMap a * (aL.algebraMap b * z)
    rw [map_mul, mul_assoc]⟩
  letI : Module.Free K L := Module.Free.of_divisionRing K L
  letI : Module.Flat A L := Module.Flat.trans A K L
  let i : N →ₐ[A] L := IsScalarTower.toAlgHom A N L
  have g₁ : Function.Injective (TensorProduct.map i.toLinearMap (LinearMap.id : B →ₗ[A] B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap (IsFractionRing.injective N L)
  have g₂ : Function.Injective (TensorProduct.map (LinearMap.id : L →ₗ[A] L) f.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  have hcomp : (Algebra.TensorProduct.map i (AlgHom.id A C)).comp
      (Algebra.TensorProduct.map (AlgHom.id A N) f) =
    (Algebra.TensorProduct.map (AlgHom.id A L) f).comp (Algebra.TensorProduct.map i (AlgHom.id A B)) := by
    apply Algebra.TensorProduct.ext'
    intro n b
    change (Algebra.TensorProduct.map i (AlgHom.id A C))
        ((Algebra.TensorProduct.map (AlgHom.id A N) f) (n ⊗ₜ[A] b)) =
      (Algebra.TensorProduct.map (AlgHom.id A L) f)
        ((Algebra.TensorProduct.map i (AlgHom.id A B)) (n ⊗ₜ[A] b))
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.id_apply]
  intro x y heq
  exact g₁ (g₂ ((AlgHom.congr_fun hcomp x).symm.trans
    ((congrArg (Algebra.TensorProduct.map i (AlgHom.id A C)) heq).trans (AlgHom.congr_fun hcomp y))))

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Normality after base change is preserved when the base and upper ring of a flat map
are localized compatibly. The upper localization has the specified scalar map. -/
theorem isIntegrallyClosed_baseChange_of_localizations
    {A B A' B' N : Type} [CommRing A] [IsDomain A] [CommRing B] [CommRing A'] [CommRing B']
    [CommRing N] [IsDomain N] [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A B']
    [Algebra A' B'] [IsScalarTower A B B'] [IsScalarTower A A' B']
    [Algebra A N] [Algebra A' N] [IsScalarTower A A' N] [Module.Flat A B]
    (M : Submonoid A) (M' : Submonoid B) [IsLocalization M A'] [IsLocalization M' B']
    (hN : Function.Injective (algebraMap A N)) (hB : Function.Injective (algebraMap B B'))
    (hNormal : ∀ [IsDomain (N ⊗[A] B)], IsIntegrallyClosed (N ⊗[A] B))
    [IsDomain (N ⊗[A'] B')] : IsIntegrallyClosed (N ⊗[A'] B') := by
  let T := N ⊗[A] B
  let T' := N ⊗[A] B'
  let e := IsLocalization.algebraTensorEquiv M A' N B'
  letI : IsDomain T' := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  let f : B →ₐ[A] B' := IsScalarTower.toAlgHom A B B'
  let g : T →ₐ[A] T' := Algebra.TensorProduct.map (AlgHom.id A N) f
  have hg : Function.Injective g := tensor_map_right_injective_of_flat hN f hB
  letI : IsDomain T := Function.Injective.isDomain g.toRingHom hg
  letI : IsIntegrallyClosed T := hNormal
  letI : Algebra T T' := g.toRingHom.toAlgebra
  letI : Algebra B T := (Algebra.TensorProduct.includeRight (R := A) (A := N) (B := B)).toRingHom.toAlgebra
  letI : Algebra B' T' := (Algebra.TensorProduct.includeRight (R := A) (A := N) (B := B')).toRingHom.toAlgebra
  letI : Algebra B T' := ((algebraMap T T').comp (algebraMap B T)).toAlgebra
  letI : IsScalarTower B T T' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower B B' T' := IsScalarTower.of_algebraMap_eq fun b => by
    change g (1 ⊗ₜ[A] b) = 1 ⊗ₜ[A] f b
    rw [show g (1 ⊗ₜ[A] b) = (AlgHom.id A N) 1 ⊗ₜ[A] f b from Algebra.TensorProduct.map_tmul _ _ _ _, map_one]
  letI : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap A T b = 1 ⊗ₜ[A] algebraMap A B b
    exact Algebra.TensorProduct.algebraMap_apply' b
  letI : IsScalarTower A B' T' := IsScalarTower.of_algebraMap_eq fun b => by
    change algebraMap A T' b = 1 ⊗ₜ[A] algebraMap A B' b
    exact Algebra.TensorProduct.algebraMap_apply' b
  letI : IsScalarTower N T T' := IsScalarTower.of_algebraMap_eq fun n => by
    change n ⊗ₜ[A] (1 : B') = g (n ⊗ₜ[A] (1 : B))
    rw [show g (n ⊗ₜ[A] (1 : B)) = n ⊗ₜ[A] f 1 from Algebra.TensorProduct.map_tmul _ _ _ _, map_one]
  letI : Algebra.IsPushout B B' T T' := by
    rw [← Algebra.IsPushout.comp_iff A _ N]
    infer_instance
  let P := Algebra.algebraMapSubmonoid T M'
  letI : IsLocalization P T' := by
    rw [← isLocalizedModule_iff_isLocalization,
      isLocalizedModule_iff_isBaseChange (S := M') (A := B')]
    exact Algebra.IsPushout.out
  have hP : P ≤ T⁰ := by
    intro x hx
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hzero
    have hunit := IsLocalization.map_units T' (⟨x, hx⟩ : P)
    exact hunit.ne_zero ((congrArg (algebraMap T T') hzero).trans (map_zero _))
  letI : IsIntegrallyClosed T' := isIntegrallyClosed_of_isLocalization T' P hP
  exact isIntegrallyClosed_of_equiv (A := T') e.symm.toRingEquiv

end

end EValuesFactorization
