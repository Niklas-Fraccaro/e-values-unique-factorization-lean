import EValuesFactorization.NormalizationFractionBaseChange

/-! Compatible fraction models after extending the coefficient field. -/

namespace EValuesFactorization

noncomputable section

open scoped TensorProduct nonZeroDivisors

set_option maxHeartbeats 1750000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A compatible fraction model remains a fraction model after scalar extension
if both scalar-extended algebras are domains. -/
theorem fractionModel_afterScalarExtension
    {k K C D : Type} [Field k] [CommRing K] [Nontrivial K] [Algebra k K]
    [CommRing C] [IsDomain C] [Algebra k C] [CommRing D] [IsDomain D] [Algebra k D]
    [IsDomain (C ⊗[k] K)] [IsDomain (D ⊗[k] K)]
    (f : C →ₐ[k] D) (e : FractionRing C ≃ₐ[k] FractionRing D)
    (he : ∀ a : C, e (algebraMap C (FractionRing C) a) = algebraMap D (FractionRing D) (f a)) :
    letI : Algebra K (C ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra K (D ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
    ∃ v : FractionRing (C ⊗[k] K) ≃ₐ[K] FractionRing (D ⊗[k] K),
      ∀ a : C ⊗[k] K, v (algebraMap _ (FractionRing (C ⊗[k] K)) a) =
        algebraMap _ (FractionRing (D ⊗[k] K)) (Algebra.TensorProduct.map f (AlgHom.id k K) a) := by
  let T := C ⊗[k] K
  let S := D ⊗[k] K
  letI : Algebra K T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra K S := Algebra.TensorProduct.rightAlgebra
  let j₀ := Algebra.TensorProduct.map f (AlgHom.id k K)
  let j : T →ₐ[K] S :=
    { j₀.toRingHom with
      commutes' := fun a => by
        change j₀ ((1 : C) ⊗ₜ[k] a) = (1 : D) ⊗ₜ[k] a
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl }
  have hf : Function.Injective f := by
    intro a b hab
    apply (IsFractionRing.injective C (FractionRing C))
    apply e.injective
    rw [he, he, hab]
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap (LinearMap.id : K →ₗ[k] K) hf Function.injective_id
  have hD (d : D) : ∃ b s : C, s ≠ 0 ∧ d * f s = f b := by
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj C⁰ (e.symm (algebraMap D (FractionRing D) d))
    have hd := congrArg e h
    rw [map_mul, e.apply_symm_apply, he, he, ← map_mul] at hd
    exact ⟨b, s, mem_nonZeroDivisors_iff_ne_zero.mp s.property,
      (IsFractionRing.injective D (FractionRing D)) hd⟩
  let i := IsScalarTower.toAlgHom K S (FractionRing S)
  have hij : Function.Injective (i.comp j) := (IsFractionRing.injective S (FractionRing S)).comp hj
  let v : FractionRing T →ₐ[K] FractionRing S :=
    IsFractionRing.liftAlgHom (A := T) (K := FractionRing T) (g := i.comp j) hij
  have hv (a : T) : v (algebraMap T (FractionRing T) a) = algebraMap S (FractionRing S) (j a) :=
    IsFractionRing.lift_algebraMap hij a
  have hElem (z : S) : ∃ a : FractionRing T, v a = algebraMap S (FractionRing S) z := by
    have hK (w : K) : ∃ c : K, ∃ t : k, algebraMap k C t ≠ 0 ∧
        w * algebraMap k K t = AlgHom.id k K c := ⟨w, 1, by simp, by simp⟩
    obtain ⟨a, s, hs, hza⟩ := tensor_denominator f (AlgHom.id k K) hD hK z
    let m : T := s ⊗ₜ[k] (1 : K)
    have hm : m ≠ 0 := (map_ne_zero_iff (Algebra.TensorProduct.includeLeft : C →ₐ[k] T)
      (Algebra.TensorProduct.includeLeft_injective (algebraMap k K).injective)).2 hs
    have hMap : j m = f s ⊗ₜ[k] (1 : K) := by
      change j₀ (s ⊗ₜ[k] (1 : K)) = _
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    refine ⟨algebraMap T (FractionRing T) a / algebraMap T (FractionRing T) m, ?_⟩
    rw [map_div₀, hv, hv]
    have hne : algebraMap S (FractionRing S) (j m) ≠ 0 := (map_ne_zero_iff _ hij).mpr hm
    symm
    apply (eq_div_iff hne).2
    rw [← map_mul, hMap, hza]
    rfl
  have hs : Function.Surjective v := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    obtain ⟨a', ha'⟩ := hElem a
    obtain ⟨b', hb'⟩ := hElem b
    exact ⟨a' / b', by rw [map_div₀, ha', hb']⟩
  exact ⟨AlgEquiv.ofBijective v ⟨v.injective, hs⟩, hv⟩

set_option maxHeartbeats 1500000 in
/-- The extended fraction model also respects the original scalar field. -/
theorem fractionModel_tensor_right
    {k A C D : Type} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing C] [IsDomain C] [Algebra k C] [CommRing D] [IsDomain D] [Algebra k D]
    [IsDomain (C ⊗[k] A)] [IsDomain (D ⊗[k] A)]
    (f : C →ₐ[k] D) (e : FractionRing C ≃ₐ[k] FractionRing D)
    (he : ∀ a : C, e (algebraMap C (FractionRing C) a) = algebraMap D (FractionRing D) (f a)) :
    ∃ v : FractionRing (C ⊗[k] A) ≃ₐ[k] FractionRing (D ⊗[k] A),
      ∀ a : C ⊗[k] A, v (algebraMap _ (FractionRing (C ⊗[k] A)) a) =
        algebraMap _ (FractionRing (D ⊗[k] A)) (Algebra.TensorProduct.map f (AlgHom.id k A) a) := by
  let T := C ⊗[k] A
  let S := D ⊗[k] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra A S := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower k A T := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower k A S := Algebra.TensorProduct.right_isScalarTower
  letI : IsScalarTower k A (FractionRing T) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k T (FractionRing T), IsScalarTower.algebraMap_apply k A T,
      IsScalarTower.algebraMap_apply A T (FractionRing T)]
  letI : IsScalarTower k A (FractionRing S) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k S (FractionRing S), IsScalarTower.algebraMap_apply k A S,
      IsScalarTower.algebraMap_apply A S (FractionRing S)]
  obtain ⟨v, hv⟩ := fractionModel_afterScalarExtension (K := A) f e he
  exact ⟨v.restrictScalars k, hv⟩

end

end EValuesFactorization
