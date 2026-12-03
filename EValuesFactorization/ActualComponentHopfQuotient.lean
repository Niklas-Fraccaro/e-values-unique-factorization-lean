import EValuesFactorization.IdentityKernelConjugation
import EValuesFactorization.NormalHopfInvariants
import WideE.ResidualConnectedReduction
import WideE.TorsorWeightDescent

/-! The finite étale component quotient of an actual group map is a group quotient. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  (f : Q →ₐc[k] H) (hf : Injective f)

local notation "J" => H ⧸ hopfKernelIdeal f

local instance : HopfAlgebra k J := (hopfKernelIdeal_isHopf f).quotientHopf
local instance : Algebra.FiniteType k J := Algebra.FiniteType.of_surjective inferInstance
  (Ideal.Quotient.mkₐ k (hopfKernelIdeal f)) (Ideal.Quotient.mkₐ_surjective k (hopfKernelIdeal f))

local notation "T" => regularKernelTorsor f (affineGroupQuotient_faithfullyFlat f hf)

set_option maxHeartbeats 2100000 in
/-- The actual finite étale component algebra is the Hopf subalgebra of
functions fixed by the normal identity component of the original kernel. -/
theorem actualComponentQuotient_isHopf (G : ComponentHopfPresentation k J) :
    letI : Algebra Q H := (f : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : IsScalarTower k Q H := IsScalarTower.of_algHom (f : Q →ₐ[k] H)
    IsHopfSubalgebra ((componentTorsorQuotient T G).restrictScalars k) := by
  letI : Algebra Q H := (f : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (f : Q →ₐ[k] H)
  letI : HopfAlgebra k G.IdentityComponent := G.identityHopf
  let D := componentTorsorQuotient T G
  letI : IsScalarTower k (↥D) H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let U := identityComponentTorsor T G
  let π := (hopfKernelIdeal_isHopf f).quotientBialgHom
  let i : H →ₐc[k] G.IdentityComponent := (identityComponentCharacterProjection G).comp π
  have hTensor : Algebra.TensorProduct.map (AlgHom.id k H) (G.identityQuotient.comp (π : H →ₐ[k] J)) =
      (Algebra.TensorProduct.map (AlgHom.id k H) G.identityQuotient).comp
        (Algebra.TensorProduct.map (AlgHom.id k H) (π : H →ₐ[k] J)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  have hCoaction (x : H) : restrictedHopfCoaction i x = U.coaction x := by
    exact AlgHom.congr_fun hTensor (Bialgebra.comulAlgHom k H x)
  apply isHopfSubalgebra_of_normalInvariants i
  · intro x
    change x ∈ D ↔ _
    rw [hCoaction]
    constructor
    · intro hx
      exact U.coaction.commutes (⟨x, hx⟩ : D)
    · intro hx
      obtain ⟨v, hv⟩ := U.exists_baseScalar_of_invariant x hx
      exact hv ▸ v.prop
  · intro A _ _ p u
    exact exists_conjugate_identityKernelPoint f G hf p u

set_option maxHeartbeats 1750000 in
/-- The intervening finite étale coordinate ring has the actual Hopf
factorization over the lower group. -/
theorem exists_actualComponentHopfQuotient (G : ComponentHopfPresentation k J) :
    letI : Algebra Q H := (f : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : IsScalarTower k Q H := IsScalarTower.of_algHom (f : Q →ₐ[k] H)
    let D := (componentTorsorQuotient T G).restrictScalars k
    let hD := actualComponentQuotient_isHopf f hf G
    letI : HopfAlgebra k D := hD.hopfAlgebra
    let h := hD.bialgHom
    ∃ j : Q →ₐc[k] D, Injective j ∧ h.comp j = f ∧ (j : Q →ₐ[k] D).toRingHom.Finite := by
  letI : Algebra Q H := (f : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (f : Q →ₐ[k] H)
  let D := (componentTorsorQuotient T G).restrictScalars k
  let hD := actualComponentQuotient_isHopf f hf G
  letI : HopfAlgebra k D := hD.hopfAlgebra
  let h := hD.bialgHom
  let Q₀ := componentTorsorQuotient T G
  let a := (f : Q →ₐ[k] H).codRestrict D fun x => Q₀.algebraMap_mem x
  have ha : D.val.comp a = (f : Q →ₐ[k] H) := rfl
  have hε : (Bialgebra.counitAlgHom k D).comp a = Bialgebra.counitAlgHom k Q := by
    change ((Bialgebra.counitAlgHom k H).comp D.val).comp a = _
    rw [AlgHom.comp_assoc, ha, BialgHomClass.counitAlgHom_comp f]
  have hΔ : (Algebra.TensorProduct.map a a).comp (Bialgebra.comulAlgHom k Q) =
      (Bialgebra.comulAlgHom k D).comp a := by
    let W := Algebra.TensorProduct.map D.val D.val
    apply AlgHom.ext
    intro x
    apply tensorAlgHom_injective D.val D.val Subtype.val_injective Subtype.val_injective
    calc
      W (((Algebra.TensorProduct.map a a).comp (Bialgebra.comulAlgHom k Q)) x) =
          (Algebra.TensorProduct.map (f : Q →ₐ[k] H) (f : Q →ₐ[k] H)) (Bialgebra.comulAlgHom k Q x) := by
        change (W.comp (Algebra.TensorProduct.map a a)) (Bialgebra.comulAlgHom k Q x) = _
        rw [← Algebra.TensorProduct.map_comp, ha]
      _ = Bialgebra.comulAlgHom k H (f x) := CoalgHomClass.map_comp_comul_apply (R := k) f x
      _ = W (((Bialgebra.comulAlgHom k D).comp a) x) :=
        (CoalgHomClass.map_comp_comul_apply (R := k) h (a x)).symm
  let j := BialgHom.ofAlgHom a (LinearMap.ext fun x => AlgHom.congr_fun hε x)
    (LinearMap.ext fun x => AlgHom.congr_fun hΔ x)
  letI : Module.Finite Q Q₀ := componentTorsorQuotient_finite T G
  have hFin : (j : Q →ₐ[k] D).toRingHom.Finite := by
    change letI : Algebra Q D := (j : Q →ₐ[k] D).toRingHom.toAlgebra; Module.Finite Q D
    have hAlg : (j : Q →ₐ[k] D).toRingHom.toAlgebra = (inferInstance : Algebra Q Q₀) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    exact hAlg.symm ▸ (inferInstance : Module.Finite Q Q₀)
  refine ⟨j, ?_, BialgHom.coe_algHom_injective ha, hFin⟩
  exact fun _ _ he => hf (congrArg Subtype.val he)

end

end EValuesFactorization
