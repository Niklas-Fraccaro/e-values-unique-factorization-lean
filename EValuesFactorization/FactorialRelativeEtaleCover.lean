import EValuesFactorization.RelativeCoverEtale
import EValuesFactorization.RelativeUnitriangularCover

/-! One finite étale pullback is factorial over every scalar field. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

attribute [local instance] tensorProduct_isDomain_of_isAlgClosed

variable {k Q B H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing B] [HopfAlgebra k B] [IsDomain B] [Algebra.FiniteType k B]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

private def scalarTensorFactorial (k P : Type u) [Field k] [IsAlgClosed k]
    [CommRing P] [IsDomain P] (a : Algebra k P) : Prop :=
  letI : Algebra k P := a
  ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] P)

set_option maxHeartbeats 2600000 in
/-- Pull back a finite étale factorial reductive cover along the actual
unitriangular quotient. The resulting single Hopf cover has finite type,
is integral, and stays factorial over all scalar fields. -/
theorem exists_factorialRelativeEtaleCover
    (j : Q →ₐc[k] B) (hj : Injective j) (hFin : (j : Q →ₐ[k] B).toRingHom.Finite)
    (hEtale : letI : Algebra Q B := (j : Q →ₐ[k] B).toRingHom.toAlgebra; Algebra.Etale Q B)
    (q : Q →ₐc[k] H) (hq : Injective q) {n : ℕ}
    (U : letI : HopfAlgebra k (H ⧸ hopfKernelIdeal q) := (hopfKernelIdeal_isHopf q).quotientHopf
      UnitriangularHopfPresentation k (H ⧸ hopfKernelIdeal q) n)
    (hFactorial : ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] B)) :
    ∃ (P : Type u) (R : CommRing P),
      letI : CommRing P := R
      ∃ (I : HopfAlgebra k P) (hDom : IsDomain P),
        letI : Algebra k P := I.toBialgebra.toAlgebra
        letI : HopfAlgebra k P := I
        letI : IsDomain P := hDom
        Algebra.FiniteType k P ∧
        ∃ i : H →ₐc[k] P, Injective i ∧ (i : H →ₐ[k] P).toRingHom.Finite ∧
          (letI : Algebra H P := (i : H →ₐ[k] P).toRingHom.toAlgebra; Algebra.Etale H P) ∧
          ∀ (K : Type u) [Field K] [Algebra k K], UniqueFactorizationMonoid (K ⊗[k] P) := by
  letI : Algebra Q B := (j : Q →ₐ[k] B).toRingHom.toAlgebra
  letI : Algebra Q H := (q : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q B := IsScalarTower.of_algHom (j : Q →ₐ[k] B)
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (q : Q →ₐ[k] H)
  let P := B ⊗[Q] H
  letI : CommRing P := inferInstanceAs (CommRing (B ⊗[Q] H))
  let aP : Algebra k P := inferInstanceAs (Algebra k (B ⊗[Q] H))
  letI : Algebra k P := aP
  let J := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k J := (hopfKernelIdeal_isHopf q).quotientHopf
  letI : Algebra.Etale Q B := hEtale
  obtain ⟨hDom, hFT, ⟨T⟩, _, I, hAlg, _, i, _, hi, _, _, hInj, hFinite, _⟩ :=
    exists_relativeUnitriangularCover (K := k) j hj hFin q hq U (hFactorial k)
  letI : IsDomain P := hDom
  have hAll (K : Type u) [Field K] [Algebra k K] : UniqueFactorizationMonoid (K ⊗[k] P) :=
    uniqueFactorizationMonoid_tensor_of_unitriangularTorsor T U (hFactorial K)
  letI : Algebra k P := I.toBialgebra.toAlgebra
  letI : HopfAlgebra k P := I
  have hiEtale := etale_of_relativeTensor_right_ringHom (i : H →ₐ[k] P).toRingHom hi
  have hType : Algebra.FiniteType k P :=
    Eq.mp (congrArg (fun a : Algebra k P => @Algebra.FiniteType k P _ _ a) hAlg.symm) hFT
  have hAll' : scalarTensorFactorial k P I.toBialgebra.toAlgebra :=
    Eq.mp (congrArg (scalarTensorFactorial k P) hAlg.symm) hAll
  exact ⟨P, inferInstance, I, hDom, hType, i, hInj, hFinite, hiEtale, hAll'⟩

end

end EValuesFactorization
