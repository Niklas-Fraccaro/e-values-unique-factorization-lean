import EValuesFactorization.CharacterTorsion
import EValuesFactorization.GeometricIntegrality
import EValuesFactorization.HopfPointTower
import EValuesFactorization.IdentityComponentCharacters
import EValuesFactorization.IdentityKernelConjugation
import EValuesFactorization.MultiplicativeTorusCoordinates
import WideE.HopfKernelTorsor
import WideE.TorsorWeightDescent

/-! A connected quotient with only scalar units is still a quotient after
restricting the original group to the actual kernel of a split character torus. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

local notation "Γ[" k ", " V "]" => normalizedGrouplikeUnits (k := k) (H := V)

private theorem splitCharacterAlgebra_injective_of_characterRestriction
    {k Λ V : Type u} [Field k] [CommGroup Λ] [CommRing V] [HopfAlgebra k V]
    (f : MonoidAlgebra k Λ →ₐc[k] V)
    (hf : Injective (hopfCharacterRestriction f)) : Injective f := by
  let χ (a : Λ) := hopfCharacterRestriction f (splitTorusMonomial k a)
  have hχ : Injective (fun a => (χ a).val.val) := by
    intro a b hab
    exact (splitTorusCharacterGroupEquiv k).injective (hf (Subtype.ext (Units.ext hab)))
  have hLinear := linearIndependent_of_distinct_grouplikes (fun a => (χ a).val.val) hχ
    (fun a => ((mem_normalizedGrouplikeUnits (χ a).val).mp (χ a).property).1)
    (fun a => ((mem_normalizedGrouplikeUnits (χ a).val).mp (χ a).property).2)
  let fₗ := (f : MonoidAlgebra k Λ →ₐ[k] V).toLinearMap
  have hfₗ : fₗ = Finsupp.linearCombination k (fun a => (χ a).val.val) := by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change f (MonoidAlgebra.single a 1) = Finsupp.linearCombination k
      (fun a => (χ a).val.val) (Finsupp.single a 1)
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  change Injective fₗ
  rw [hfₗ]
  exact hLinear.finsuppLinearCombination_injective

variable {k A H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

set_option maxHeartbeats 1300000 in
private theorem hopfCharacterRestriction_kernel_injective_of_constantUnits
    (i : A →ₐc[k] H) (hi : Injective i)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A)) :
    letI := (hopfKernelIdeal_isHopf i).quotientHopf
    Injective (hopfCharacterRestriction (hopfKernelIdeal_isHopf i).quotientBialgHom) := by
  let V := H ⧸ hopfKernelIdeal i
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf i).quotientHopf
  let π := (hopfKernelIdeal_isHopf i).quotientBialgHom
  change Injective (hopfCharacterRestriction π)
  apply (injective_iff_map_eq_one (hopfCharacterRestriction π)).mpr
  intro u hu
  let w : Hˣ := u.val
  obtain ⟨hΔ, hε⟩ := (mem_normalizedGrouplikeUnits w).mp u.property
  have hπ : π (w : H) = 1 := congrArg (fun z : Γ[k, V] => (z.val : V)) hu
  letI : Algebra A H := (i : A →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k A H := IsScalarTower.of_algHom (i : A →ₐ[k] H)
  let T := regularKernelTorsor i (affineGroupQuotient_faithfullyFlat i hi)
  let L : H →ₐ[k] H ⊗[k] V := Algebra.TensorProduct.includeLeft
  have hFix : T.coaction (w : H) = L (w : H) := by
    change (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] V))
      (Coalgebra.comul (R := k) (w : H)) = _
    rw [hΔ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (w : H) ⊗ₜ[k] π (w : H) = L (w : H)
    rw [hπ]
    rfl
  have hFix' : T.coaction (↑w⁻¹ : H) = L (↑w⁻¹ : H) := by
    have h : Units.map T.coaction.toMonoidHom w = Units.map L.toMonoidHom w := Units.ext hFix
    exact congrArg (fun z : (H ⊗[k] V)ˣ => (↑z⁻¹ : H ⊗[k] V)) h
  obtain ⟨x, hx⟩ := T.exists_baseScalar_of_invariant (w : H) hFix
  obtain ⟨y, hy⟩ := T.exists_baseScalar_of_invariant (↑w⁻¹ : H) hFix'
  have hxy : x * y = 1 := by
    apply hi
    change algebraMap A H (x * y) = algebraMap A H 1
    rw [map_mul, hx, hy, Units.mul_inv, map_one]
  obtain ⟨a, ha⟩ := hUnits ⟨x, y, hxy, (mul_comm y x).trans hxy⟩
  have hw : algebraMap k H a = (w : H) := by
    rw [IsScalarTower.algebraMap_apply k A H, ha]
    exact hx
  have ha₁ : a = 1 := by
    have h := congrArg (Bialgebra.counitAlgHom k H) hw
    change Bialgebra.counitAlgHom k H (algebraMap k H a) = _ at h
    rw [(Bialgebra.counitAlgHom k H).commutes] at h
    exact h.trans hε
  apply Subtype.ext
  apply Units.ext
  change (w : H) = 1
  rw [← hw, ha₁, map_one]

set_option maxHeartbeats 1500000 in
/-- A split character torus upstairs imposes no restriction on the image in
an affine group with only scalar units. Lift a point, then correct its torus
value using the identity component of the kernel of the first quotient. -/
theorem hopfPointRestriction_actualCharacterKernel_surjective_of_constantUnits
    {Λ : Type u} [AddCommGroup Λ] [Algebra.FiniteType k (AddMonoidAlgebra k Λ)]
    (i : A →ₐc[k] H) (hi : Injective i)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A))
    (b : AddMonoidAlgebra k Λ →ₐc[k] H) (hb : Injective b) :
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    Surjective (fun p : (H ⧸ hopfKernelIdeal b) →ₐ[k] k =>
      p.comp (((hopfKernelIdeal_isHopf b).quotientBialgHom.comp i :
        A →ₐc[k] (H ⧸ hopfKernelIdeal b)) : A →ₐ[k] (H ⧸ hopfKernelIdeal b))) := by
  let D := AddMonoidAlgebra k Λ
  letI : IsDomain D := Function.Injective.isDomain (b : D →ₐ[k] H) hb
  let V := H ⧸ hopfKernelIdeal i
  let W := H ⧸ hopfKernelIdeal b
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf i).quotientHopf
  letI : HopfAlgebra k W := (hopfKernelIdeal_isHopf b).quotientHopf
  let π : H →ₐc[k] V := (hopfKernelIdeal_isHopf i).quotientBialgHom
  let ρ : H →ₐc[k] W := (hopfKernelIdeal_isHopf b).quotientBialgHom
  letI : Algebra.FiniteType k V := Algebra.FiniteType.of_surjective inferInstance
    (π : H →ₐ[k] V) Ideal.Quotient.mk_surjective
  letI : IsReduced V :=
    hopfKernel_isReduced_of_domain i hi (affineGroupQuotient_faithfullyFlat i hi)
  obtain ⟨P⟩ := nonempty_componentHopfPresentation
    (hopfAntipodeAlgHom k V) (hopfAntipodeAlgHom_toLinearMap (k := k) (H := V))
  let C := P.IdentityComponent
  letI : HopfAlgebra k C := P.identityHopf
  letI : IsDomain C := P.identityComponent_isDomain
  letI : Algebra.FiniteType k C := P.identityComponent_finiteType
  let q : V →ₐc[k] C := identityComponentCharacterProjection P
  have hπb : Injective (hopfCharacterRestriction (π.comp b)) := by
    rw [hopfCharacterRestriction_comp]
    exact (hopfCharacterRestriction_kernel_injective_of_constantUnits i hi hUnits).comp
      (hopfCharacterRestriction_injective b hb)
  obtain ⟨n, hn, hExp⟩ := exists_identityComponent_character_kernel_exponent P
  let f : D →ₐc[k] C := q.comp (π.comp b)
  have hChar : Injective (hopfCharacterRestriction f) :=
    hopfCharacterRestriction_comp_injective_of_kernel_exponent (π.comp b) q hπb
      character_eq_one_of_positive_power_eq_one n hn hExp
  let e : MonoidAlgebra k (Multiplicative Λ) →ₐc[k] D := multiplicativeTorusToAdditiveBialgHom
  have he : Bijective e :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := k) (k := k) (G := Λ)).symm.bijective
  have hfe : Injective (f.comp e) := by
    apply splitCharacterAlgebra_injective_of_characterRestriction
    rw [hopfCharacterRestriction_comp]
    exact hChar.comp (hopfCharacterRestriction_injective e he.1)
  have hf : Injective f := by
    intro x y h
    obtain ⟨x, rfl⟩ := he.2 x
    obtain ⟨y, rfl⟩ := he.2 y
    exact congrArg e (hfe h)
  letI : Group (D →ₐ[k] k) := hopfPointGroup
  letI : Group (A →ₐ[k] k) := hopfPointGroup
  letI : Group (H →ₐ[k] k) := hopfPointGroup
  let I := hopfPointPrecompose (A := k) i
  let B := hopfPointPrecompose (A := k) b
  intro a
  obtain ⟨p, hp⟩ := hopfPointRestriction_surjective_of_injective i hi a
  obtain ⟨c, hc⟩ := hopfPointRestriction_surjective_of_injective f hf (B p)⁻¹
  let u := (c.comp (q : V →ₐ[k] C)).comp (π : H →ₐ[k] V)
  have hBu : B u = (B p)⁻¹ := hc
  have hIu : I u = 1 := by
    change (c.comp (q : V →ₐ[k] C)).comp
      ((π : H →ₐ[k] V).comp (i : A →ₐ[k] H)) = _
    rw [show (π : H →ₐ[k] V).comp (i : A →ₐ[k] H) = hopfPointOne from
      hopfKernel_mk_precompose i, hopfPointOne_postcompose]
    rfl
  have hBp : B (p * u) = 1 := by rw [map_mul, hBu, mul_inv_cancel]
  obtain ⟨z, hz⟩ := exists_hopfKernelPoint_of_identity b (p * u) hBp
  refine ⟨z, ?_⟩
  change z.comp ((ρ : H →ₐ[k] W).comp (i : A →ₐ[k] H)) = a
  rw [← AlgHom.comp_assoc, hz]
  change I (p * u) = a
  rw [map_mul, hIu, mul_one]
  exact hp

/-- In coordinates the original quotient embeds into the character-kernel
coordinate algebra. -/
theorem actualCharacterKernel_injective_of_constantUnits
    {Λ : Type u} [AddCommGroup Λ] [Algebra.FiniteType k (AddMonoidAlgebra k Λ)]
    (i : A →ₐc[k] H) (hi : Injective i)
    (hUnits : ∀ u : Aˣ, ∃ a : k, algebraMap k A a = (u : A))
    (b : AddMonoidAlgebra k Λ →ₐc[k] H) (hb : Injective b) :
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    Injective ((hopfKernelIdeal_isHopf b).quotientBialgHom.comp i) := by
  let W := H ⧸ hopfKernelIdeal b
  letI : HopfAlgebra k W := (hopfKernelIdeal_isHopf b).quotientHopf
  letI : IsDomain A := Function.Injective.isDomain (i : A →ₐ[k] H) hi
  let f : A →ₐc[k] W := (hopfKernelIdeal_isHopf b).quotientBialgHom.comp i
  change Injective f
  intro x y hxy
  by_contra h
  obtain ⟨p, hp⟩ := exists_algHom_ne_zero_of_finiteType (k := k) (sub_ne_zero.mpr h)
  obtain ⟨q, hq⟩ := hopfPointRestriction_actualCharacterKernel_surjective_of_constantUnits
    i hi hUnits b hb p
  apply hp
  rw [map_sub, sub_eq_zero, ← AlgHom.congr_fun hq x, ← AlgHom.congr_fun hq y]
  exact congrArg q hxy

end

end EValuesFactorization
