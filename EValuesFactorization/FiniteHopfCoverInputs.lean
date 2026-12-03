import WideE.AffineGroupQuotient

/-! Dominant finite Hopf covers give the faithful flatness and finite type
needed for realizing the same cover on a differential torsor. -/

noncomputable section

open Function WideE

namespace EValuesFactorization

universe u

variable {k Q H : Type u} [Field k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [IsDomain H]

/-- A finite map from the lower coordinate ring makes the actual cover
finite type, and dominance then gives faithful flatness of the same map. -/
theorem finiteHopfCover_finiteType_and_faithfullyFlat
    (j : Q →ₐc[k] H) (hj : Injective j) (hFinite : (j : Q →ₐ[k] H).toRingHom.Finite) :
    letI : Algebra Q H := (j : Q →ₐ[k] H).toRingHom.toAlgebra
    Algebra.FiniteType k H ∧ Module.FaithfullyFlat Q H := by
  let j₀ : Q →ₐ[k] H := j
  letI : Algebra Q H := j₀.toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom j₀
  letI : Module.Finite Q H := hFinite
  letI : Algebra.FiniteType k H := Algebra.FiniteType.trans (S := Q) inferInstance inferInstance
  exact ⟨inferInstance, affineGroupQuotient_faithfullyFlat j hj⟩

end EValuesFactorization
