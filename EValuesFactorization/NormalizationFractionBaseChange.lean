import EValuesFactorization.Ramification
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.Localization

/-! Fraction fields and finiteness of finite-stage tensor models of normalizations. -/

namespace EValuesFactorization

open scoped TensorProduct nonZeroDivisors

/-- Every element of the tensor of the two localized algebras admits a common
denominator from the left algebra. Denominators of the right algebra come from
the common scalar ring and hence also clear in the left factor. -/
private theorem tensor_denominator
    {R B C J L : Type*} [CommRing R] [CommRing B] [IsDomain B]
    [CommRing C] [CommRing J] [CommRing L]
    [Algebra R B] [Algebra R C] [Algebra R J] [Algebra R L]
    (f : B →ₐ[R] J) (g : C →ₐ[R] L)
    (hLeft : ∀ u : J, ∃ b s : B, s ≠ 0 ∧ u * f s = f b)
    (hRight : ∀ v : L, ∃ c : C, ∃ t : R, algebraMap R B t ≠ 0 ∧
      v * algebraMap R L t = g c)
    (z : J ⊗[R] L) :
    ∃ x : B ⊗[R] C, ∃ s : B, s ≠ 0 ∧
      z * (f s ⊗ₜ[R] (1 : L)) = Algebra.TensorProduct.map f g x := by
  let leftB : B →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeLeft
  let leftJ : J →ₐ[R] J ⊗[R] L := Algebra.TensorProduct.includeLeft
  let d := leftJ.comp f
  let j := Algebra.TensorProduct.map f g
  have hDen (b : B) : j (leftB b) = d b := by
    change j (b ⊗ₜ[R] (1 : C)) = f b ⊗ₜ[R] (1 : L)
    simp only [j, Algebra.TensorProduct.map_tmul, map_one]
  change ∃ x, ∃ s, s ≠ 0 ∧ z * d s = j x
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, one_ne_zero, by rw [zero_mul, map_zero]⟩
  | tmul u v =>
    obtain ⟨b, s, hs, hb⟩ := hLeft u
    obtain ⟨c, t, ht, hc⟩ := hRight v
    refine ⟨b ⊗ₜ[R] c, s * algebraMap R B t, mul_ne_zero hs ht, ?_⟩
    change (u ⊗ₜ[R] v) * (f (s * algebraMap R B t) ⊗ₜ[R] (1 : L)) =
      j (b ⊗ₜ[R] c)
    rw [Algebra.TensorProduct.tmul_mul_tmul, map_mul, ← mul_assoc, hb, f.commutes, mul_one]
    calc
      (f b * algebraMap R J t) ⊗ₜ[R] v = (t • f b) ⊗ₜ[R] v := by
        rw [Algebra.smul_def, mul_comm]
      _ = f b ⊗ₜ[R] (t • v) := by
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      _ = j (b ⊗ₜ[R] c) := by
        rw [Algebra.smul_def, mul_comm, hc]
        rfl
  | add z w hz hw =>
    obtain ⟨x, s, hs, hx⟩ := hz
    obtain ⟨y, t, ht, hy⟩ := hw
    refine ⟨x * leftB t + y * leftB s, s * t, mul_ne_zero hs ht, ?_⟩
    calc
      (z + w) * d (s * t) = (z * d s) * d t + (w * d t) * d s := by
        rw [map_mul, add_mul]
        ac_rfl
      _ = j (x * leftB t + y * leftB s) := by
        rw [hx, hy, map_add, map_mul, map_mul, hDen, hDen]

section CanonicalMap

variable {R B J L E : Type*} [CommRing R] [CommRing B] [CommRing J] [CommRing L]
  [CommRing E] [Algebra R B] [Algebra R J] [Algebra B J] [IsScalarTower R B J]
  [Algebra R L] [Algebra J E]

/-- The canonical map from the tensor model of normalization to the field
model of the scalar-extended generic fiber. -/
noncomputable def normalizationTensorFieldMap (e : J ⊗[R] L ≃ₐ[J] E) :
    B ⊗[R] integralClosure R L →+* E :=
  e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B J)
      (integralClosure R L).val).toRingHom

theorem normalizationTensorFieldMap_injective [IsDomain B] [IsFractionRing B J]
    [Module.Flat R B] [Module.Flat R L] (e : J ⊗[R] L ≃ₐ[J] E) :
    Function.Injective (normalizationTensorFieldMap (B := B) e) := by
  have h := TensorProduct.map_injective_of_flat_flat'
    (IsScalarTower.toAlgHom R B J).toLinearMap (integralClosure R L).val.toLinearMap
    (IsFractionRing.injective B J) Subtype.val_injective
  exact e.injective.comp h

theorem normalizationTensorFieldMap_algebraMap (e : J ⊗[R] L ≃ₐ[J] E) (b : B) :
    normalizationTensorFieldMap e (algebraMap B (B ⊗[R] integralClosure R L) b) =
      algebraMap J E (algebraMap B J b) := by
  change e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B J)
    (integralClosure R L).val (b ⊗ₜ[R] (1 : integralClosure R L))) = _
  rw [Algebra.TensorProduct.map_tmul, map_one]
  exact e.commutes (algebraMap B J b)

/-- The canonical generic-fiber map respects the algebra structure over the
upper base stage. -/
theorem normalizationTensorFieldMap_isScalarTower [Algebra B E] [IsScalarTower B J E]
    (e : J ⊗[R] L ≃ₐ[J] E) :
    letI : Algebra (B ⊗[R] integralClosure R L) E :=
      (normalizationTensorFieldMap e).toAlgebra
    IsScalarTower B (B ⊗[R] integralClosure R L) E := by
  letI : Algebra (B ⊗[R] integralClosure R L) E :=
    (normalizationTensorFieldMap e).toAlgebra
  apply IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[R] integralClosure R L)
  intro b
  change algebraMap B E b =
    normalizationTensorFieldMap e (algebraMap B (B ⊗[R] integralClosure R L) b)
  rw [normalizationTensorFieldMap_algebraMap, IsScalarTower.algebraMap_apply B J E]

end CanonicalMap

section FractionField

variable {R B K J L E : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Field K] [Field J] [Field L] [Field E]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra R B] [Algebra R J] [Algebra B J] [IsScalarTower R B J] [IsFractionRing B J]
  [Algebra J E] [Module.Flat R B]

include K in
omit [IsDomain R] in
private theorem flat_fraction_extension : Module.Flat R L := by
  letI : Module.Flat R K := IsLocalization.flat K R⁰
  letI : Module.Free K L := Module.Free.of_divisionRing K L
  exact Module.Flat.trans R K L

/-- For a flat injective stage transition and an algebraic generic extension,
the scalar-extended field is the fraction field of the tensor model whenever
the scalar-extended generic fiber is a field. -/
theorem normalizationTensorFieldMap_isFractionRing [Algebra.IsAlgebraic K L]
    (hRB : Function.Injective (algebraMap R B)) (e : J ⊗[R] L ≃ₐ[J] E) :
    letI : Algebra (B ⊗[R] integralClosure R L) E :=
      (normalizationTensorFieldMap e).toAlgebra
    IsFractionRing (B ⊗[R] integralClosure R L) E := by
  let C := integralClosure R L
  let T := B ⊗[R] C
  let j := normalizationTensorFieldMap (B := B) e
  letI : Algebra T E := j.toAlgebra
  letI : Module.Flat R L := flat_fraction_extension (K := K)
  have hj : Function.Injective j := normalizationTensorFieldMap_injective e
  letI : IsDomain T := Function.Injective.isDomain j hj
  letI : IsLocalization (Algebra.algebraMapSubmonoid C R⁰) L :=
    IsIntegralClosure.isLocalization R K L C
  let f : B →ₐ[R] J := IsScalarTower.toAlgHom R B J
  let g : C →ₐ[R] L := (integralClosure R L).val
  have hLeft (u : J) : ∃ b s : B, s ≠ 0 ∧ u * f s = f b := by
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj B⁰ u
    exact ⟨b, s, mem_nonZeroDivisors_iff_ne_zero.mp s.property, h⟩
  have hRight (v : L) : ∃ c : C, ∃ t : R, algebraMap R B t ≠ 0 ∧
      v * algebraMap R L t = g c := by
    obtain ⟨⟨c, d⟩, hd⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid C R⁰) v
    obtain ⟨t, ht, hd'⟩ := d.property
    change v * algebraMap C L (d : C) = algebraMap C L c at hd
    rw [← hd', ← IsScalarTower.algebraMap_apply R C L] at hd
    exact ⟨c, t, (map_ne_zero_iff _ hRB).2 (mem_nonZeroDivisors_iff_ne_zero.mp ht), hd⟩
  change IsFractionRing T E
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hj).2
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property))
  · intro z
    obtain ⟨x, b, hb, h⟩ := tensor_denominator f g hLeft hRight (e.symm z)
    have hDen : algebraMap B T b ≠ 0 := by
      intro hzero
      have hImage : algebraMap J E (algebraMap B J b) ≠ 0 :=
        (map_ne_zero_iff _ (RingHom.injective (algebraMap J E))).2
          ((map_ne_zero_iff _ (IsFractionRing.injective B J)).2 hb)
      apply hImage
      rw [← normalizationTensorFieldMap_algebraMap e b, hzero, map_zero]
    refine ⟨⟨x, ⟨algebraMap B T b, mem_nonZeroDivisors_iff_ne_zero.mpr hDen⟩⟩, ?_⟩
    have h' := congrArg e h
    rw [map_mul, e.apply_symm_apply] at h'
    change z * e (algebraMap J (J ⊗[R] L) (algebraMap B J b)) = j x at h'
    rw [e.commutes] at h'
    change z * j (algebraMap B T b) = j x
    rw [normalizationTensorFieldMap_algebraMap]
    exact h'
  · intro x y heq
    exact ⟨1, by rw [hj heq]⟩

/-- The normal finite-stage tensor model is the new integral closure.
Finiteness and finite presentation hold even when the new base is not
Noetherian. -/
theorem normalization_of_flat_field_model [IsNoetherianRing R] [IsIntegrallyClosed R]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra B E] [IsScalarTower B J E]
    [IsIntegrallyClosed (B ⊗[R] integralClosure R L)]
    (hRB : Function.Injective (algebraMap R B)) (e : J ⊗[R] L ≃ₐ[J] E) :
    letI : Algebra (B ⊗[R] integralClosure R L) E :=
      (normalizationTensorFieldMap e).toAlgebra
    IsIntegralClosure (B ⊗[R] integralClosure R L) B E ∧
      Module.Finite B (integralClosure B E) ∧ Algebra.FinitePresentation B (integralClosure B E) := by
  letI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L _
  letI : Module.Flat R L := flat_fraction_extension (K := K)
  let j := normalizationTensorFieldMap (B := B) e
  letI : IsDomain (B ⊗[R] integralClosure R L) :=
    Function.Injective.isDomain j (normalizationTensorFieldMap_injective e)
  letI : Algebra (B ⊗[R] integralClosure R L) E := j.toAlgebra
  letI : IsScalarTower B (B ⊗[R] integralClosure R L) E :=
    normalizationTensorFieldMap_isScalarTower e
  letI : IsFractionRing (B ⊗[R] integralClosure R L) E :=
    normalizationTensorFieldMap_isFractionRing (K := K) hRB e
  exact normalization_of_tensor_model

/-- The identification with the new integral closure uses the canonical embedding into
the field model of the scalar-extended generic fiber. -/
noncomputable def normalizationEquiv_of_flat_field_model [IsNoetherianRing R] [IsIntegrallyClosed R]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra B E] [IsScalarTower B J E]
    [IsIntegrallyClosed (B ⊗[R] integralClosure R L)]
    (hRB : Function.Injective (algebraMap R B)) (e : J ⊗[R] L ≃ₐ[J] E) :
    B ⊗[R] integralClosure R L ≃ₐ[B] integralClosure B E := by
  let T := B ⊗[R] integralClosure R L
  letI : Algebra T E := (normalizationTensorFieldMap e).toAlgebra
  letI : IsScalarTower B T E := normalizationTensorFieldMap_isScalarTower e
  letI : IsIntegralClosure T B E := (normalization_of_flat_field_model (K := K) hRB e).1
  exact IsIntegralClosure.equiv B T E (integralClosure B E)

/-- In the ambient field, the normalization equivalence agrees with the canonical tensor map. -/
theorem normalizationEquiv_of_flat_field_model_apply [IsNoetherianRing R] [IsIntegrallyClosed R]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra B E] [IsScalarTower B J E]
    [IsIntegrallyClosed (B ⊗[R] integralClosure R L)]
    (hRB : Function.Injective (algebraMap R B)) (e : J ⊗[R] L ≃ₐ[J] E)
    (x : B ⊗[R] integralClosure R L) :
    (normalizationEquiv_of_flat_field_model (K := K) hRB e x : E) =
      normalizationTensorFieldMap e x := by
  let T := B ⊗[R] integralClosure R L
  letI : Algebra T E := (normalizationTensorFieldMap e).toAlgebra
  letI : IsScalarTower B T E := normalizationTensorFieldMap_isScalarTower e
  letI : IsIntegralClosure T B E := (normalization_of_flat_field_model (K := K) hRB e).1
  exact IsIntegralClosure.algebraMap_equiv B T E (integralClosure B E) x

end FractionField

end EValuesFactorization
