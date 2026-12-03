import EValuesFactorization.CofinalFactorialHopfStages
import EValuesFactorization.RelativeHopfCoverRealization
import EValuesFactorization.RelativeUnitriangularCover

/-! The proper adjoint square realizes a factorial cover of the whole
original stage after pulling back over its reductive quotient. -/

noncomputable section

open WideE Function
open scoped TensorProduct

namespace EValuesFactorization

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k D Q B H L K : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing D] [HopfAlgebra k D]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]
  [CommRing L] [HopfAlgebra k L] [IsDomain L] [Field K] [Algebra k K]

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A later realization over the proper adjoint quotient contains the
original stage in a factorial Hopf subalgebra, provided its lifted
reductive quotient is factorial and the original kernel is unitriangular. -/
theorem exists_factorialHopfStage_of_realizedAdjointSquare
    (i : D →ₐc[k] Q) [Module.Finite k (Q ⧸ hopfKernelIdeal i)]
    (j : Q →ₐc[k] B) (hj : Injective j) (hFin : (j : Q →ₐ[k] B).toRingHom.Finite)
    (q : Q →ₐc[k] H) (hq : Injective q) {n : ℕ}
    (U : letI : HopfAlgebra k (H ⧸ hopfKernelIdeal q) := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n)
    (t : H →ₐc[k] L) (v : B →ₐc[k] L) (ht : Injective t)
    (hSquare : (v.comp j).comp i = (t.comp q).comp i)
    (hB : UniqueFactorizationMonoid B) (hK : UniqueFactorizationMonoid (K ⊗[k] B)) :
    ∃ S : Subalgebra k L, (t : H →ₐ[k] L).range ≤ S ∧ IsFactorialHopfStage K S := by
  letI : Algebra Q B := (j : Q →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra Q H := (q : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q B := IsScalarTower.of_algHom (j : Q →ₐ[k] B)
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (q : Q →ₐ[k] H)
  let P := B ⊗[Q] H
  let J := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf q).quotientHopf
  obtain ⟨hDom, hType, ⟨T⟩, hScalar, I, hAlg, l, r, hl, hr, _, _, _, hFinR, _⟩ :=
    exists_relativeUnitriangularCover (K := K) j hj hFin q hq U hK
  letI : CommRing P := Algebra.TensorProduct.instCommRing
  letI : IsDomain P := hDom
  letI : Algebra B P := Algebra.TensorProduct.leftAlgebra
  letI : IsScalarTower k B P := inferInstanceAs (IsScalarTower k B (B ⊗[Q] H))
  have hB₀ : UniqueFactorizationMonoid (k ⊗[k] B) :=
    (Algebra.TensorProduct.lid k B).symm.toMulEquiv.uniqueFactorizationMonoid hB
  have hP₀ : UniqueFactorizationMonoid P :=
    (Algebra.TensorProduct.lid k P).toMulEquiv.uniqueFactorizationMonoid
      (uniqueFactorizationMonoid_tensor_of_unitriangularTorsor (R := k) T U hB₀)
  obtain ⟨w, hw, _, hwt⟩ := exists_relativeHopfCoverRealization i j q rfl rfl t v ht hSquare
    I hAlg l r hl hr hFinR
  let kP : Algebra k P := inferInstance
  have hAlg' : I.toBialgebra.toAlgebra = kP := hAlg
  let properties (A : Algebra k P) : Prop :=
    letI : Algebra k P := A
    letI : Module k P := A.toModule
    letI : SMul k P := A.toSMul
    letI : IsDomain (K ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed
    Algebra.FiniteType k P ∧ UniqueFactorizationMonoid (K ⊗[k] P)
  have hOld : properties kP := ⟨hType, hScalar⟩
  have hNew : properties I.toBialgebra.toAlgebra :=
    Eq.mp (congrArg properties hAlg'.symm) hOld
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : Module k P := Algebra.toModule
  letI : SMul k P := Algebra.toSMul
  letI : HopfAlgebra k P := I
  letI : Algebra.FiniteType k P := hNew.1
  letI : IsDomain (K ⊗[k] P) := tensorProduct_isDomain_of_isAlgClosed
  have hP : UniqueFactorizationMonoid (K ⊗[k] P) := hNew.2
  refine ⟨(w : P →ₐ[k] L).range, ?_, isFactorialHopfStage_range (K := K) w hw hP₀ hP⟩
  rintro a ⟨x, rfl⟩
  exact ⟨r x, DFunLike.congr_fun hwt x⟩

end EValuesFactorization
