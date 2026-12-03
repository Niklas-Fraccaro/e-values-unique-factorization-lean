import EValuesFactorization.FiniteCoverKernelCentral
import EValuesFactorization.IntegralKernelTransitions
import EValuesFactorization.RelativeHopfTensor
import EValuesFactorization.UnitriangularTorsorFactorial
import Mathlib.RingTheory.RingHom.Finite
import WideE.AffineGroupQuotient

/-! Pull back a primitive reductive cover to the actual total group. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k Q B H K : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing K] [Algebra k K] [IsDomain K]

set_option maxHeartbeats 2300000 in
/-- The pullback of a finite reductive cover along the actual quotient is
the relative tensor product. It is integral and factorial after tensoring
if the covered reductive quotient is factorial and the original kernel
has a unitriangular presentation. -/
theorem exists_relativeUnitriangularCover
    (j : Q →ₐc[k] B) (hj : Injective j) (hFin : (j : Q →ₐ[k] B).toRingHom.Finite)
    (q : Q →ₐc[k] H) (hq : Injective q) {n : ℕ}
    (U : letI : HopfAlgebra k (H ⧸ hopfKernelIdeal q) := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n)
    (hFactorial : UniqueFactorizationMonoid (K ⊗[k] B)) :
    letI : Algebra Q B := (j : Q →ₐ[k] B).toRingHom.toAlgebra
    letI : Algebra Q H := (q : Q →ₐ[k] H).toRingHom.toAlgebra
    letI : IsScalarTower k Q B := IsScalarTower.of_algHom (j : Q →ₐ[k] B)
    letI : IsScalarTower k Q H := IsScalarTower.of_algHom (q : Q →ₐ[k] H)
    let P := B ⊗[Q] H
    letI : CommRing P := inferInstanceAs (CommRing (B ⊗[Q] H))
    letI : Algebra k P := inferInstanceAs (Algebra k (B ⊗[Q] H))
    let J := H ⧸ hopfKernelIdeal q
    letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf q).quotientHopf
    ∃ hDom : IsDomain P,
      letI : IsDomain P := hDom
      letI : IsDomain (K ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed (A := K) (C := P)
      Algebra.FiniteType k P ∧ Nonempty (AffineHopfTorsor k B P J) ∧
      UniqueFactorizationMonoid (K ⊗[k] P) ∧
      ∃ I : HopfAlgebra k P,
        I.toBialgebra.toAlgebra = (inferInstance : Algebra k P) ∧
        letI : Algebra k P := I.toBialgebra.toAlgebra
        letI : Module k P := Algebra.toModule
        letI : HopfAlgebra k P := I
        ∃ (l : B →ₐc[k] P) (r : H →ₐc[k] P),
          (l : B →ₐ[k] P).toRingHom = Algebra.TensorProduct.includeLeftRingHom ∧
          (r : H →ₐ[k] P).toRingHom = (Algebra.TensorProduct.includeRight : H →ₐ[Q] P).toRingHom ∧
          l.comp j = r.comp q ∧ Injective l ∧ Injective r ∧
          (r : H →ₐ[k] P).toRingHom.Finite ∧ Module.Finite k (P ⧸ hopfKernelIdeal r) := by
  letI : Algebra Q B := (j : Q →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra Q H := (q : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q B := IsScalarTower.of_algHom (j : Q →ₐ[k] B)
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (q : Q →ₐ[k] H)
  let P := B ⊗[Q] H
  letI : CommRing P := inferInstanceAs (CommRing (B ⊗[Q] H))
  letI : Algebra k P := inferInstanceAs (Algebra k (B ⊗[Q] H))
  let J := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf q).quotientHopf
  letI : Module.FaithfullyFlat Q H := affineGroupQuotient_faithfullyFlat q hq
  letI : Module.FaithfullyFlat Q B := affineGroupQuotient_faithfullyFlat j hj
  let T : AffineHopfTorsor k Q H J := regularKernelTorsor q inferInstance
  let T' : AffineHopfTorsor k B P J := T.baseChange (A := B)
  letI : Algebra.FiniteType k J := T.group_finiteType
  letI : FiniteDimensional k (HopfCotangent k J) := hopfCotangent_finiteDimensional k J
  letI : FiniteDimensional k (hopfInvariantDerivations k J) :=
    (hopfLieVectorInvariantDerivations (k := k) (H := J)).finiteDimensional
  let c := U.logarithmPolynomialEquiv (Module.finBasis k (hopfInvariantDerivations k J))
  letI : IsDomain J := Equiv.isDomain c.symm.toRingEquiv
  letI : IsDomain P := affineHopfTorsor_isDomain_of_integralKernel T'
  letI : IsDomain (K ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed (A := K) (C := P)
  have hType : Algebra.FiniteType k P := Algebra.FiniteType.trans (S := B) inferInstance T'.finiteType
  have hUFD : UniqueFactorizationMonoid (K ⊗[k] P) :=
    uniqueFactorizationMonoid_tensor_of_unitriangularTorsor T' U hFactorial
  letI : Algebra H P := Algebra.TensorProduct.rightAlgebra
  have hFinite : (algebraMap H P).Finite := RingHom.finite_isStableUnderBaseChange Q B H P hFin
  have hLeft : Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* P) :=
    Algebra.TensorProduct.includeLeft_injective (R := Q) (S := Q) (A := B) (B := H) hq
  have hRight : Injective (algebraMap H P) := Algebra.TensorProduct.includeRight_injective hj
  refine ⟨inferInstance, hType, ⟨T'⟩, hUFD, ?_⟩
  obtain ⟨I, hAlg, l, r, hl, hr, hSquare⟩ := exists_relativeTensorHopf j q
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : Module k P := Algebra.toModule
  letI : HopfAlgebra k P := I
  have hl' : Injective l := by
    change Injective (l : B →ₐ[k] P).toRingHom
    rw [hl]
    exact hLeft
  have hr' : Injective r := by
    change Injective (r : H →ₐ[k] P).toRingHom
    rw [hr]
    exact hRight
  have hFin' : (r : H →ₐ[k] P).toRingHom.Finite := hr.symm ▸ hFinite
  exact ⟨I, hAlg, l, r, hl, hr, hSquare, hl', hr', hFin', coverKernel_finite_of_finite r hFin'⟩

end

end EValuesFactorization
