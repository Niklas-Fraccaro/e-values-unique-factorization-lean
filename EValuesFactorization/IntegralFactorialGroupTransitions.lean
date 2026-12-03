import EValuesFactorization.ActualComponentHopfQuotient
import EValuesFactorization.FiniteHopfCoverConstantUnits
import EValuesFactorization.HopfKernelPrimeStages

/-! Factorial affine groups with only constant units give integral transition kernels. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [IsDomain Q] [UniqueFactorizationMonoid Q]
  [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H]

set_option maxHeartbeats 2300000 in
/-- The kernel of a dominant transition is integral if the lower stage is
factorial and the upper stage has only constant units. -/
theorem isDomain_hopfKernel_of_factorial_constantUnits
    (f : Q →ₐc[k] H) (hf : Injective f)
    (hUnits : ∀ u : Hˣ, ∃ c : k, algebraMap k H c = (u : H)) :
    IsDomain (H ⧸ hopfKernelIdeal f) := by
  classical
  letI : Algebra Q H := (f : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (f : Q →ₐ[k] H)
  let J := H ⧸ hopfKernelIdeal f
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf f).quotientHopf
  have hFlat := affineGroupQuotient_faithfullyFlat f hf
  let T := regularKernelTorsor f hFlat
  letI : Algebra.FiniteType k J := T.group_finiteType
  letI : IsReduced J := hopfKernel_isReduced_of_domain f hf hFlat
  obtain ⟨G⟩ := nonempty_componentHopfPresentation (hopfAntipodeAlgHom k J)
    (hopfAntipodeAlgHom_toLinearMap (k := k) (H := J))
  let D := componentTorsorQuotient T G
  let D₀ := D.restrictScalars k
  let hD := actualComponentQuotient_isHopf f hf G
  letI : HopfAlgebra k D₀ := hD.hopfAlgebra
  obtain ⟨j, hj, hSquare, hFin⟩ := exists_actualComponentHopfQuotient f hf G
  letI : Module.Finite Q D := componentTorsorQuotient_finite T G
  letI : IsScalarTower k Q (↥D) := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply k Q H c)
  letI : Algebra.FiniteType k D₀ :=
    (Algebra.FiniteType.trans (S := Q) inferInstance
      (inferInstance : Algebra.FiniteType Q (↥D)) : Algebra.FiniteType k (↥D))
  letI : IsDomain D₀ := Function.Injective.isDomain D₀.val.toRingHom Subtype.val_injective
  have hUnits₀ (u : D₀ˣ) : ∃ c : k, algebraMap k D₀ c = (u : D₀) := by
    obtain ⟨c, hc⟩ := hUnits (Units.map D₀.val.toMonoidHom u)
    exact ⟨c, Subtype.ext hc⟩
  have hSurj := surjective_finiteHopfCover_of_constantUnits j hj hFin hUnits₀
  have hBase (x : Q) : algebraMap Q D x = j x := by
    apply Subtype.ext
    exact (BialgHom.congr_fun hSquare x).symm
  let e : Q ≃ₐ[Q] D := AlgEquiv.ofBijective (Algebra.ofId Q D)
    ⟨fun _ _ h => hj ((hBase _).symm.trans (h.trans (hBase _))), fun x => by
      obtain ⟨y, hy⟩ := hSurj x
      exact ⟨y, (hBase y).trans hy⟩⟩
  letI : Module.Free Q D := Module.Free.of_equiv e.toLinearEquiv
  have hRank : Module.finrank Q D = 1 := e.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self Q)
  have hTensorRank : Module.finrank H (H ⊗[Q] D) = 1 := Module.finrank_baseChange.trans hRank
  letI := G.index_finite
  have hSplit := (componentTorsorQuotient_split T G).toLinearEquiv.finrank_eq
  have hCard : Fintype.card G.Index = 1 :=
    (Module.finrank_pi (R := H)).symm.trans (hSplit.symm.trans hTensorRank)
  letI : Subsingleton G.Index := Fintype.card_le_one_iff_subsingleton.mp hCard.le
  have hId : G.idempotent G.identityIndex = 1 := by
    have h := G.complete.complete
    rw [Finset.sum_eq_single G.identityIndex] at h
    · exact h
    · intro i _ hi
      exact (hi (Subsingleton.elim _ _)).elim
    · simp
  let I : Ideal J := Ideal.span {1 - G.idempotent G.identityIndex}
  have hI : I = ⊥ := by simp [I, hId]
  letI : IsDomain G.IdentityComponent := G.identityComponent_isDomain
  have hInj : Injective G.identityQuotient.toRingHom := by
    apply (RingHom.injective_iff_ker_eq_bot G.identityQuotient.toRingHom).mpr
    exact (show RingHom.ker G.identityQuotient.toRingHom = I from Ideal.mk_ker).trans hI
  exact Function.Injective.isDomain G.identityQuotient.toRingHom hInj

end

end EValuesFactorization
