import EValuesFactorization.EtaleIntegralClosure
import EValuesFactorization.RationalFunctionScalarExtension
import EValuesFactorization.ScalarNormalizationCompositum
import EValuesFactorization.ScalarStageEtale
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Etale.Field

/-! Scalar composita in rational function fields and their normalizations. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct

attribute [local instance 4000] Algebra.toModule Algebra.toSMul

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- The canonical multiplication map identifies the tensor product with the
compositum of a rational function field and the embedded finite scalar field. -/
def scalarCompositumTensorEquiv
    {K F L ι : Type} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    (e : FractionRing (MvPolynomial ι K) ≃ₐ[K] F) (C : IntermediateField K L)
    [FiniteDimensional K C] (hC : IntermediateField.adjoin F (C : Set L) = ⊤) :
    F ⊗[K] C ≃ₐ[F] L := by
  let T := F ⊗[K] C
  letI : Algebra C (FractionRing (MvPolynomial ι K) ⊗[K] C) := Algebra.TensorProduct.rightAlgebra
  let d : T ≃+* FractionRing (MvPolynomial ι C) :=
    (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : C ≃ₐ[K] C)).toRingEquiv.trans
      (rationalFunctionScalarExtensionEquiv K C ι).toRingEquiv
  letI : IsDomain T := Function.Injective.isDomain d.toRingHom d.injective
  letI : Field T := (isField_of_isIntegral_of_isField' (Field.toIsField F)).toField
  let f : T →ₐ[F] L := Algebra.TensorProduct.lift (Algebra.ofId F L) C.val (fun _ _ => Commute.all _ _)
  have hr : IntermediateField.adjoin F (C : Set L) ≤ f.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    refine ⟨(1 : F) ⊗ₜ[K] (⟨x, hx⟩ : C), ?_⟩
    change (algebraMap F L 1) * x = x
    rw [map_one, one_mul]
  rw [hC, top_le_iff] at hr
  have hf : Function.Surjective f := fun x => by
    change x ∈ f.fieldRange
    rw [hr]
    exact IntermediateField.mem_top
  exact AlgEquiv.ofBijective f ⟨f.injective, hf⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- An embedded finite scalar field generating a compositum with a rational
function field is its relative algebraic closure of the original scalars. -/
theorem algebraicClosure_eq_of_scalarCompositum
    {K F L ι : Type} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    (e : FractionRing (MvPolynomial ι K) ≃ₐ[K] F) (C : IntermediateField K L)
    [FiniteDimensional K C] (hC : IntermediateField.adjoin F (C : Set L) = ⊤) :
    algebraicClosure K L = C := by
  let Q := MvPolynomial ι C
  let T := F ⊗[K] C
  letI : Algebra C T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra C (FractionRing (MvPolynomial ι K) ⊗[K] C) := Algebra.TensorProduct.rightAlgebra
  let d := Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : C ≃ₐ[K] C)
  let v : T ≃ₐ[C] FractionRing Q :=
    { d.toRingEquiv.trans (rationalFunctionScalarExtensionEquiv K C ι).toRingEquiv with
      commutes' := fun c => by
        change rationalFunctionScalarExtensionEquiv K C ι
          (d ((1 : F) ⊗ₜ[K] c)) = algebraMap C (FractionRing Q) c
        change rationalFunctionScalarExtensionEquiv K C ι
          (e.symm 1 ⊗ₜ[K] c) = algebraMap C (FractionRing Q) c
        rw [map_one]
        exact (rationalFunctionScalarExtensionEquiv K C ι).commutes c }
  let a := scalarCompositumTensorEquiv e C hC
  have ha (c : C) : a (algebraMap C T c) = algebraMap C L c := by
    change (algebraMap F L 1) * (c : L) = (c : L)
    rw [map_one, one_mul]
  let b : T ≃ₐ[C] L := { a.toRingEquiv with commutes' := ha }
  let u := b.symm.trans v
  apply le_antisymm
  · intro x hx
    have hInt : IsIntegral C x := (mem_algebraicClosure_iff'.mp hx).tower_top (A := C)
    have hu : u x ∈ algebraicClosure C (FractionRing Q) :=
      mem_algebraicClosure_iff'.mpr (hInt.map u.toAlgHom)
    rw [algebraicClosure_eq_bot_of_mvPolynomial_fraction (ι := ι)] at hu
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hu
    have hcx : algebraMap C L c = x :=
      u.injective ((u.commutes c).trans hc)
    exact hcx ▸ c.property
  · intro x hx
    exact mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral (R := K) (⟨x, hx⟩ : C)).map C.val)

set_option maxHeartbeats 1500000 in
/-- The finite scalar extension of a normal algebra is its normalization in
the corresponding compositum when the generic field is rational. -/
theorem finiteEtale_normalization_of_scalarCompositum
    {K R L ι : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra K R] [Algebra K (FractionRing R)] [IsScalarTower K R (FractionRing R)]
    [Field L] [Algebra (FractionRing R) L] [Algebra R L] [Algebra K L]
    [IsScalarTower R (FractionRing R) L] [IsScalarTower K R L] [IsScalarTower K (FractionRing R) L]
    (e : FractionRing (MvPolynomial ι K) ≃ₐ[K] FractionRing R) (C : IntermediateField K L)
    [FiniteDimensional K C] (hC : IntermediateField.adjoin (FractionRing R) (C : Set L) = ⊤) :
    Algebra.Etale R (integralClosure R L) := by
  letI : Algebra.FormallyEtale K C := Algebra.FormallyEtale.of_isSeparable K C
  letI : Algebra.FinitePresentation K C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.Etale K C := ⟨inferInstance, inferInstance⟩
  let D := R ⊗[K] C
  let F := FractionRing R
  let T := F ⊗[R] D
  letI : Algebra D T := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R D T := Algebra.TensorProduct.right_isScalarTower
  letI : Module.Flat R D := inferInstance
  letI : IsIntegralClosure D R T := finiteEtale_isIntegralClosure_genericFiber_of_flat
  let t : T ≃ₐ[F] L := (Algebra.TensorProduct.cancelBaseChange K R F F C).trans
    (scalarCompositumTensorEquiv e C hC)
  let u : D ≃ₐ[R] integralClosure R L := normalizationEquivOfGenericFiber (t.restrictScalars R)
  exact Algebra.Etale.of_equiv u

set_option maxHeartbeats 1500000 in
/-- Over a normal ring with scalar étale models and a rational generic
field, étale normalizations are exactly the finite scalar composita. -/
theorem HasScalarEtaleModels.normalization_etale_iff_scalarCompositum
    {K R L ι : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra K R] [Algebra K (FractionRing R)] [IsScalarTower K R (FractionRing R)]
    [Field L] [Algebra (FractionRing R) L] [Algebra R L] [Algebra K L]
    [IsScalarTower R (FractionRing R) L] [IsScalarTower K R L] [IsScalarTower K (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] [Module.Finite R (integralClosure R L)]
    (h : HasScalarEtaleModels K R) (e : FractionRing (MvPolynomial ι K) ≃ₐ[K] FractionRing R) :
    Algebra.Etale R (integralClosure R L) ↔
      FiniteDimensional K (algebraicClosure K L) ∧
      IntermediateField.adjoin (FractionRing R) (algebraicClosure K L : Set L) = ⊤ := by
  constructor
  · intro hEtale
    letI : Algebra.Etale R (integralClosure R L) := hEtale
    obtain ⟨T, ring, scalars, finite, _, ⟨eT⟩⟩ := h (integralClosure R L)
    letI : CommRing T := ring
    letI : Algebra K T := scalars
    letI : Module.Finite K T := finite
    letI : IsFractionRing (integralClosure R L) L :=
      integralClosure.isFractionRing_of_finite_extension (FractionRing R) L
    obtain ⟨C, hFinite, hTop⟩ :=
      exists_scalarCompositum_of_scalarNormalization (F := FractionRing R) eT
    letI : FiniteDimensional K C := hFinite
    rw [algebraicClosure_eq_of_scalarCompositum e C hTop]
    exact ⟨hFinite, hTop⟩
  · rintro ⟨hFinite, hTop⟩
    letI : FiniteDimensional K (algebraicClosure K L) := hFinite
    exact finiteEtale_normalization_of_scalarCompositum e _ hTop

end

end EValuesFactorization
