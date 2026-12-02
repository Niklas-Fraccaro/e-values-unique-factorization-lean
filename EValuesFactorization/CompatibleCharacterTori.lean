import EValuesFactorization.CartanCharacterTorus
import EValuesFactorization.CharacterTorsion
import EValuesFactorization.HopfSubgroupPreimage
import EValuesFactorization.IdentityComponentCharacters
import WideE.HopfCartier

/-! A lift of a detecting torus along a faithfully flat transition can be
chosen to detect the characters upstairs. -/

namespace EValuesFactorization

noncomputable section

open WideE

universe u

private theorem splitTorusMap_injective_of_characterRestriction {k Λ Λ' : Type*}
    [Field k] [CommGroup Λ] [CommGroup Λ']
    (f : MonoidAlgebra k Λ →ₐc[k] MonoidAlgebra k Λ')
    (hChar : Function.Injective (hopfCharacterRestriction f)) : Function.Injective f := by
  have hi : Function.Injective (splitTorusLatticeMap k f) :=
    (splitTorusCharacterGroupEquiv k).symm.injective.comp
      (hChar.comp (splitTorusCharacterGroupEquiv k).injective)
  rw [← mapDomainBialgHom_splitTorusLatticeMap k f]
  exact MonoidAlgebra.mapDomain_injective hi

variable {k H A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing A] [IsDomain A] [HopfAlgebra k A] [Algebra.FiniteType k A]

set_option maxHeartbeats 1300000 in
/-- For a closed split torus detecting every character downstairs, there is a
closed split torus upstairs detecting every upstairs character and mapping
onto the given torus. The coordinate square uses the original transition. -/
theorem exists_characterDetectingTorus_lift {ι τ : Type}
    (d : ι → τ → k) (f : H →ₐc[k] diagonalWeightAlgebra k d)
    (hf : Function.Surjective f) (hChar : Function.Injective (splitTorusCharacterRestriction k f))
    (i : H →ₐc[k] A) (hi : Function.Injective i)
    (hFlat : letI : Algebra H A := (i : H →ₐ[k] A).toRingHom.toAlgebra; Module.FaithfullyFlat H A) :
    ∃ (l m : ℕ) (d' : Fin l → Fin m → k)
      (F : A →ₐc[k] diagonalWeightAlgebra k d')
      (t : diagonalWeightAlgebra k d →ₐc[k] diagonalWeightAlgebra k d'),
      Function.Surjective F ∧ Function.Injective t ∧ t.comp f = F.comp i ∧
      Function.Injective (splitTorusCharacterRestriction k F) ∧
      (∃ r : ℕ, Nonempty (Basis (Fin r) ℤ (diagonalCharacterLattice d'))) ∧
      ∃ r : ℕ, Nonempty (Basis (Fin r) ℤ (Additive (normalizedGrouplikeUnits (k := k) (H := A)))) := by
  let T := diagonalWeightAlgebra k d
  letI : Algebra.FiniteType k T := Algebra.FiniteType.of_surjective inferInstance (f : H →ₐ[k] T) hf
  letI : IsReduced T := hopfIsReduced_of_charZero k T
  let R := HopfSubgroupPreimage i f
  let hR := hopfSubgroupPreimageIdeal_isHopf i f hf
  letI : HopfAlgebra k R := hR.quotientHopf
  letI : Algebra.FiniteType k R := hopfSubgroupPreimage_finiteType i f
  letI : IsReduced R := hopfIsReduced_of_charZero k R
  obtain ⟨P⟩ := nonempty_componentHopfPresentation (hopfAntipodeAlgHom k R)
    (hopfAntipodeAlgHom_toLinearMap (k := k) (H := R))
  let C := P.IdentityComponent
  letI : HopfAlgebra k C := P.identityHopf
  letI : IsDomain C := P.identityComponent_isDomain
  letI : Algebra.FiniteType k C := P.identityComponent_finiteType
  let p := hR.quotientBialgHom
  let j := hopfSubgroupPreimageBialgHom i f hf
  let q := identityComponentCharacterProjection P
  have hCharF : Function.Injective (hopfCharacterRestriction f) := by
    intro a b hab
    apply hChar
    exact congrArg (splitTorusCharacterGroupEquiv k).symm hab
  have hP := hopfCharacterRestriction_preimage_injective i hi hFlat f hf hCharF
  have hJ : Function.Injective (hopfCharacterRestriction j) :=
    hopfCharacterRestriction_injective j (hopfSubgroupPreimageAlgHom_injective i f hf hFlat)
  obtain ⟨n, hn, hExp⟩ := exists_identityComponent_character_kernel_exponent P
  have hPC : Function.Injective (hopfCharacterRestriction (q.comp p)) :=
    hopfCharacterRestriction_comp_injective_of_kernel_exponent p q hP
      character_eq_one_of_positive_power_eq_one n hn hExp
  have hJC : Function.Injective (hopfCharacterRestriction (q.comp j)) :=
    hopfCharacterRestriction_comp_injective_of_kernel_exponent j q hJ
      (splitTorusCharacter_eq_one_of_positive_power_eq_one d) n hn hExp
  obtain ⟨l, m, d', g, hg, hCharG, hBasis, _⟩ := exists_characterDetectingTorus (k := k) (H := C)
  let F := g.comp (q.comp p)
  let t := g.comp (q.comp j)
  have hSurj : Function.Surjective F :=
    hg.comp (P.identityQuotient_surjective.comp Ideal.Quotient.mk_surjective)
  have hCharG' : Function.Injective (hopfCharacterRestriction g) := by
    intro a b hab
    exact hCharG (congrArg (splitTorusCharacterGroupEquiv k).symm hab)
  have hCharF' : Function.Injective (splitTorusCharacterRestriction k F) := by
    have h : Function.Injective (hopfCharacterRestriction F) := by
      rw [show F = g.comp (q.comp p) from rfl, hopfCharacterRestriction_comp]
      exact hCharG'.comp hPC
    exact (splitTorusCharacterGroupEquiv k).symm.injective.comp h
  have ht : Function.Injective t := by
    apply splitTorusMap_injective_of_characterRestriction
    rw [show t = g.comp (q.comp j) from rfl, hopfCharacterRestriction_comp]
    exact hCharG'.comp hJC
  have hSquare : t.comp f = F.comp i := by
    have h := hopfSubgroupPreimageBialgHom_comp i f hf
    refine BialgHom.ext fun x => ?_
    exact congrArg (fun z : R => g (q z)) (DFunLike.congr_fun h x)
  obtain ⟨r, ⟨b⟩⟩ := hBasis
  exact ⟨l, m, d', F, t, hSurj, ht, hSquare, hCharF', ⟨r, ⟨b⟩⟩,
    exists_characterLatticeBasis_of_torus_restriction F b hCharF'⟩

end

end EValuesFactorization
