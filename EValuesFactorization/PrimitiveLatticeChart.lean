import EValuesFactorization.CorootCharacterExtensionCoordinates
import EValuesFactorization.PrimitiveWeightExtension
import EValuesFactorization.TripleLaurentPolynomialChart

/-! A primitive coroot enlargement has explicit Laurent coordinates. -/

namespace EValuesFactorization

noncomputable section

open Function

/-- The finite torus lattice enlargement, its Laurent basis and its fundamental weights. -/
structure PrimitiveLatticeChart (k X Y I : Type*) [Field k]
    [AddCommGroup X] [AddCommGroup Y] (i : X →+ Y) (ν : I → Y →+ ℤ) where
  rank : ℕ
  basis : Basis (Fin rank) ℤ Y
  injective : Injective i
  finiteIndex : Finite (Y ⧸ i.range)
  coordinateDomain : IsDomain (AddMonoidAlgebra k Y)
  finiteType : Algebra.FiniteType k (AddMonoidAlgebra k Y)
  torsionFree : NoZeroSMulDivisors ℤ Y
  weight : I → Y
  weight_self : ∀ s, ν s (weight s) = 1
  weight_other : ∀ s t, s ≠ t → ν t (weight s) = 0

variable {k X I : Type*} [Field k] [AddCommGroup X] [NoZeroSMulDivisors ℤ X]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 850000 in
/-- Choose Laurent coordinates on the actual finite-index lattice extension. -/
def primitiveLatticeChart (ν : I → X →+ ℤ) (m : ℤ)
    (hm : m ≠ 0) (h : IsPrimitiveCorootExtension ν m) :
    PrimitiveLatticeChart k X (CorootCharacterExtension (simpleCorootPairingMap ν) m) I
      (corootCharacterInclusion (simpleCorootPairingMap ν) m).toAddMonoidHom
      (extendedCorootPairingCoordinate (simpleCorootPairingMap ν) m) := by
  let v := simpleCorootPairingMap ν
  let Y := CorootCharacterExtension v m
  let b := corootCharacterExtensionBasis v m
  let e : AddMonoidAlgebra k Y ≃ₐ[k] LaurentLattice (Fin b.1) k :=
    AddMonoidAlgebra.domCongr k k b.2.repr.toAddEquiv
  have hw := exists_primitive_extendedCorootCharacters v m h.pairing_surjective
  exact
    { rank := b.1
      basis := b.2
      injective := corootCharacterInclusion_injective v hm
      finiteIndex := h.finiteIndex
      coordinateDomain := Equiv.isDomain e.toRingEquiv
      finiteType := finiteType_corootCharacterExtensionTorus v m
      torsionFree := inferInstanceAs (NoZeroSMulDivisors ℤ Y)
      weight := hw.choose
      weight_self := hw.choose_spec.1
      weight_other := hw.choose_spec.2 }

end

end EValuesFactorization
