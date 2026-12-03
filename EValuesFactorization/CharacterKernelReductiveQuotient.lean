import EValuesFactorization.BlockDiagonalCharacterDescent
import EValuesFactorization.CharacterTorsion
import EValuesFactorization.CompatibleKernelSections
import EValuesFactorization.MultiplicativeTorusCoordinates

/-! Passage to the character kernel preserves the actual unitriangular
kernel of the reductive quotient. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

local notation "Γ[" R "]" => normalizedGrouplikeUnits (k := k) (H := R)

set_option maxHeartbeats 850000 in
/-- The unitriangular kernel of a quotient has no nontrivial characters, so
pullback identifies the full character groups. -/
theorem hopfCharacterRestriction_bijective_of_unitriangularKernel
    (q : Q →ₐc[k] H) (hq : Injective q) {n : ℕ}
    (U : letI := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n) :
    Bijective (hopfCharacterRestriction q) := by
  let V := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf q).quotientHopf
  let π := (hopfKernelIdeal_isHopf q).quotientBialgHom
  let flat := affineGroupQuotient_faithfullyFlat q hq
  letI : IsReduced V := hopfKernel_isReduced_of_domain q hq flat
  refine ⟨hopfCharacterRestriction_injective q hq, fun u =>
    exists_character_of_trivial_hopfKernel q hq flat u ?_⟩
  let v := hopfCharacterRestriction π u
  change v = 1
  apply Subtype.ext
  exact eq_one_of_unitriangular_normalized_unit U.matrix.val U.comul U.counit U.upper
    U.diagonal U.generates v.val ((mem_normalizedGrouplikeUnits v.val).mp v.property).2

set_option maxHeartbeats 850000 in
/-- The map defined by any family of characters factors through a quotient
that induces a bijection on characters. -/
theorem exists_characterAlgebraFactor_of_bijectiveRestriction
    {Λ : Type u} [AddCommGroup Λ] (b : AddMonoidAlgebra k Λ →ₐc[k] H)
    (q : Q →ₐc[k] H) (hq : Bijective (hopfCharacterRestriction q)) :
    ∃ c : AddMonoidAlgebra k Λ →ₐc[k] Q, q.comp c = b := by
  let m : MonoidAlgebra k (Multiplicative Λ) →ₐc[k] AddMonoidAlgebra k Λ :=
    multiplicativeTorusToAdditiveBialgHom
  let e := MulEquiv.ofBijective (hopfCharacterRestriction q) hq
  let χ := (hopfCharacterRestriction (b.comp m)).comp (splitTorusMonomial k)
  let χ₀ : Multiplicative Λ →* Γ[Q] := e.symm.toMonoidHom.comp χ
  let γ : Multiplicative Λ →* Qˣ := (Subgroup.subtype Γ[Q]).comp χ₀
  let c := characterGroupBialgHom γ
    (fun a => ((mem_normalizedGrouplikeUnits _).mp (χ₀ (Multiplicative.ofAdd a)).property).1)
    (fun a => ((mem_normalizedGrouplikeUnits _).mp (χ₀ (Multiplicative.ofAdd a)).property).2)
  refine ⟨c, ?_⟩
  apply BialgHom.coe_algHom_injective
  apply AddMonoidAlgebra.algHom_ext
  intro a
  change q (c (AddMonoidAlgebra.single a 1)) = b (AddMonoidAlgebra.single a 1)
  rw [characterGroupBialgHom_single, one_smul]
  change q ((χ₀ (Multiplicative.ofAdd a)).val : Q) = _
  have h := congrArg (fun u : Γ[H] => (u.val : H)) (e.apply_symm_apply (χ (Multiplicative.ofAdd a)))
  change q ((χ₀ (Multiplicative.ofAdd a)).val : Q) =
    b (m (MonoidAlgebra.single (Multiplicative.ofAdd a) 1)) at h
  rw [multiplicativeTorusToAdditiveBialgHom_single] at h
  exact h

set_option maxHeartbeats 2200000 in
/-- Passing the reductive quotient to the identity fibers of compatible
character maps preserves injectivity and the unitriangular presentation. -/
theorem exists_unitriangularCharacterKernelProjection
    {T : Type u} [CommRing T] [HopfAlgebra k T]
    (q : Q →ₐc[k] H) (hq : Injective q)
    (c : T →ₐc[k] Q) (b : T →ₐc[k] H) (h : q.comp c = b) {n : ℕ}
    (U : letI := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n) :
    letI := (hopfKernelIdeal_isHopf c).quotientHopf
    letI := (hopfKernelIdeal_isHopf b).quotientHopf
    ∃ r : (Q ⧸ hopfKernelIdeal c) →ₐc[k] (H ⧸ hopfKernelIdeal b),
      Injective r ∧ r.comp (hopfKernelIdeal_isHopf c).quotientBialgHom =
        (hopfKernelIdeal_isHopf b).quotientBialgHom.comp q ∧
      letI := (hopfKernelIdeal_isHopf r).quotientHopf
      Nonempty (UnitriangularHopfPresentation k ((H ⧸ hopfKernelIdeal b) ⧸ hopfKernelIdeal r) n) := by
  let Q₀ := Q ⧸ hopfKernelIdeal c
  let H₀ := H ⧸ hopfKernelIdeal b
  letI : HopfAlgebra k Q₀ := (hopfKernelIdeal_isHopf c).quotientHopf
  letI : HopfAlgebra k H₀ := (hopfKernelIdeal_isHopf b).quotientHopf
  let π : Q →ₐc[k] Q₀ := (hopfKernelIdeal_isHopf c).quotientBialgHom
  let ρ : H →ₐc[k] H₀ := (hopfKernelIdeal_isHopf b).quotientBialgHom
  let j : Q →ₐ[k] H := q
  have hFlat := affineGroupQuotient_faithfullyFlat q hq
  letI : Algebra Q H := j.toRingHom.toAlgebra
  letI : Module.FaithfullyFlat Q H := hFlat
  have hComp : q.comp c = b.comp (BialgHom.id k T) := h
  let r : Q₀ →ₐc[k] H₀ := hopfKernelMap c b q (BialgHom.id k T) hComp
  have hr : r.comp π = ρ.comp q := rfl
  have hb : (hopfKernelIdeal c).map j.toRingHom = hopfKernelIdeal b := by
    change ((RingHom.ker (Bialgebra.counitAlgHom k T).toRingHom).map
      (c : T →ₐ[k] Q).toRingHom).map j.toRingHom = _
    rw [Ideal.map_map]
    change (RingHom.ker (Bialgebra.counitAlgHom k T).toRingHom).map
      ((q.comp c : T →ₐc[k] H) : T →ₐ[k] H).toRingHom = hopfKernelIdeal b
    rw [h]
    rfl
  have hInj : Injective r := (hopfKernelMap_injective_iff c b q (BialgHom.id k T) hComp).mpr (by
    rw [← hb]
    exact (hopfKernelIdeal c).comap_map_eq_self_of_faithfullyFlat (B := H))
  let V := H ⧸ hopfKernelIdeal q
  let W := H₀ ⧸ hopfKernelIdeal r
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf q).quotientHopf
  letI : HopfAlgebra k W := (hopfKernelIdeal_isHopf r).quotientHopf
  let w : V →ₐc[k] W := hopfKernelMap q r ρ π hr.symm
  have hw : Surjective w := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk (hopfKernelIdeal q) a, rfl⟩
  exact ⟨r, hInj, hr, ⟨unitriangularPresentationOfSurjectiveHopf U w hw⟩⟩

end

end EValuesFactorization
