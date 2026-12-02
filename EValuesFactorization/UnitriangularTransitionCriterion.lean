import EValuesFactorization.CompatibleKernelPoints
import EValuesFactorization.UnitriangularLinearCoordinates
import WideE.HopfConnectedDomain

/-! Dominance of a unitriangular transition is a linear surjectivity condition. -/

namespace EValuesFactorization

noncomputable section

open Function WideE

universe u

section Transition

variable {k A H : Type u} [Field k] [CharZero k]
  [CommRing A] [HopfAlgebra k A] [CommRing H] [HopfAlgebra k H]
  {n m : ℕ} (P : UnitriangularHopfPresentation k A n) (Q : UnitriangularHopfPresentation k H m)
  (f : A →ₐc[k] H)

include P Q in
/-- In logarithmic coordinates, lifting a group point is exactly lifting a
Lie vector along the differential. -/
theorem unitriangularPointPrecompose_surjective_iff :
    (Surjective fun q : H →ₐ[k] k => q.comp (f : A →ₐ[k] H)) ↔
      Surjective (hopfInvariantDerivationsMap f) := by
  constructor
  · intro h D
    obtain ⟨p, hp⟩ := P.logarithm_surjective D
    obtain ⟨q, hq⟩ := h p
    change q.comp (f : A →ₐ[k] H) = p at hq
    refine ⟨Q.logarithm q, ?_⟩
    rw [← Q.logarithm_natural P f q, hq, hp]
  · intro h p
    obtain ⟨D, hD⟩ := h (P.logarithm p)
    obtain ⟨q, hq⟩ := Q.logarithm_surjective D
    refine ⟨q, P.logarithm_injective ?_⟩
    rw [Q.logarithm_natural P f q, hq, hD]

include P Q in
/-- For unitriangular groups over an algebraically closed characteristic-zero
field, coordinate injectivity is equivalent to differential surjectivity. -/
theorem unitriangularHopfMap_injective_iff_differential_surjective [IsAlgClosed k] :
    Injective f ↔ Surjective (hopfInvariantDerivationsMap f) := by
  letI : Algebra.FiniteType k A := P.finiteType
  letI : Algebra.FiniteType k H := Q.finiteType
  letI : IsReduced A := hopfIsReduced_of_charZero k A
  letI : IsReduced H := hopfIsReduced_of_charZero k H
  constructor
  · intro hf
    letI : ConnectedSpace (PrimeSpectrum H) :=
      unitriangular_connectedSpace Q.matrix.val Q.comul Q.counit Q.upper Q.diagonal Q.generates
    letI : IsDomain H := hopfDomain_of_connected_reduced (k := k) (H := H)
    have hFlat := affineGroupQuotient_faithfullyFlat f hf
    apply (unitriangularPointPrecompose_surjective_iff P Q f).mp
    intro p
    exact exists_kPoint_lift_of_algHom_faithfullyFlat (f : A →ₐ[k] H) hFlat p
  · intro h x y he
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply isNilpotent_of_eq_zero_at_points (k := k)
    intro p
    obtain ⟨q, rfl⟩ := (unitriangularPointPrecompose_surjective_iff P Q f).mpr h p
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg q he)

end Transition

section Kernels

variable {k Q A S B : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [HopfAlgebra k S] [CommRing B] [HopfAlgebra k B]

/-- For actual unitriangular kernels, the contraction condition on the
identity-fiber ideals can be proved by a linear Lie algebra calculation. -/
theorem hopfKernelIdeal_contraction_iff_differential_surjective
    (j : Q →ₐc[k] A) (j' : S →ₐc[k] B) (i : A →ₐc[k] B) (r : Q →ₐc[k] S)
    (hSquare : i.comp j = j'.comp r) {n m : ℕ} :
    let K := A ⧸ hopfKernelIdeal j
    let L := B ⧸ hopfKernelIdeal j'
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
    letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
    ∀ (_ : UnitriangularHopfPresentation k K n) (_ : UnitriangularHopfPresentation k L m),
      (hopfKernelIdeal j').comap (i : A →ₐ[k] B).toRingHom = hopfKernelIdeal j ↔
        Surjective (hopfInvariantDerivationsMap (hopfKernelMap j j' i r hSquare)) := by
  intro K L P P'
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf j).quotientHopf
  letI : HopfAlgebra k L := (hopfKernelIdeal_isHopf j').quotientHopf
  exact (hopfKernelMap_injective_iff j j' i r hSquare).symm.trans
    (unitriangularHopfMap_injective_iff_differential_surjective P P' (hopfKernelMap j j' i r hSquare))

end Kernels

end

end EValuesFactorization
