import EValuesFactorization.LatticeReducedFibers
import EValuesFactorization.LatticeSplitComplement
import EValuesFactorization.ExponentialSplitStage
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-! Domain-valued base changes of arbitrary finite exponential lattice inclusions. -/

noncomputable section

open scoped TensorProduct

namespace EValuesFactorization

section TensorComparisons

variable {R A B S G : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]

private theorem isDomain_tensor_of_splitAlgebra [IsDomain B] [AddCommGroup G]
    [UniqueSums G] (e : A ≃ₐ[R] AddMonoidAlgebra R G) :
    IsDomain (A ⊗[R] B) := by
  let f : A ⊗[R] B ≃ₐ[R] AddMonoidAlgebra B G :=
    (Algebra.TensorProduct.comm R A B).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) e).trans
        ((addMonoidAlgebraBaseChangeEquiv R B G).restrictScalars R))
  exact Function.Injective.isDomain f.toRingEquiv.toRingHom f.injective

variable [CommRing S] [Algebra R S]

private theorem isReduced_tensor_of_tower [Algebra A S] [IsScalarTower R A S]
    (hr : IsReduced ((A ⊗[R] B) ⊗[A] S)) : IsReduced (B ⊗[R] S) := by
  letI := hr
  let e : ((A ⊗[R] B) ⊗[A] S) ≃+* (B ⊗[R] S) :=
    (Algebra.TensorProduct.comm A (A ⊗[R] B) S).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange R A A S B).toRingEquiv.trans
        (Algebra.TensorProduct.comm R S B).toRingEquiv)
  exact isReduced_of_injective e.symm e.symm.injective

/-- Reducedness of the quotient by the image of a principal generator. -/
def principalFiberReduced (f : A →+* S) (p : A) : Prop :=
  IsReduced (S ⧸ Ideal.span ({f p} : Set S))

private theorem principalFiberReduced_baseChange
    (p : A) (hr : IsReduced ((A ⧸ Ideal.span ({p} : Set A)) ⊗[R] S)) :
    principalFiberReduced (algebraMap A (A ⊗[R] S)) p := by
  let I := Ideal.span ({p} : Set A)
  let T := A ⊗[R] S
  letI : IsReduced ((A ⧸ I) ⊗[R] S) := hr
  let e : (T ⧸ I.map (algebraMap A T)) ≃+* ((A ⧸ I) ⊗[R] S) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T I).toRingEquiv.trans
      ((Algebra.TensorProduct.comm A T (A ⧸ I)).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange R A A (A ⧸ I) S).toRingEquiv)
  have he : IsReduced (T ⧸ I.map (algebraMap A T)) := isReduced_of_injective e e.injective
  change IsReduced (T ⧸ (Ideal.span ({p} : Set A)).map (algebraMap A T)) at he
  rw [Ideal.map_span, Set.image_singleton] at he
  exact he

end TensorComparisons

universe u v

section ReducedBases

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Every domain-valued base change of this algebra is reduced. -/
def HasReducedDomainBaseChange : Prop :=
  ∀ (B : Type v) [CommRing B] [IsDomain B] [Algebra R B], IsReduced (B ⊗[R] S)

/-- Principal prime fibers are reduced after arbitrary base change. -/
def HasReducedPrincipalBaseChange : Prop :=
  ∀ (B : Type v) [CommRing B] [Algebra R B] {p : B}, Prime p →
    principalFiberReduced (algebraMap B (B ⊗[R] S)) p

end ReducedBases

section ReducedBaseComparisons

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]

private theorem hasReducedDomainBaseChange_of_splitTower
    {G : Type*} [AddCommGroup G] [UniqueSums G]
    (e : A ≃ₐ[R] AddMonoidAlgebra R G)
    (h : HasReducedDomainBaseChange.{u, max u v} A S) :
    HasReducedDomainBaseChange.{u, v} R S := by
  intro B _ _ _
  letI : IsDomain (A ⊗[R] B) := isDomain_tensor_of_splitAlgebra e
  exact isReduced_tensor_of_tower (R := R) (A := A) (B := B) (S := S) (h (A ⊗[R] B))

end ReducedBaseComparisons

private theorem hasReducedPrincipalBaseChange_of_reducedDomainBaseChange
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (h : HasReducedDomainBaseChange.{u, v} R S) : HasReducedPrincipalBaseChange.{u, v} R S := by
  intro B _ _ p hp
  let I := Ideal.span ({p} : Set B)
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  letI : IsDomain (B ⧸ I) := Ideal.Quotient.isDomain I
  exact principalFiberReduced_baseChange (R := R) (A := B) (S := S) p (h (B ⧸ I))

section Lattice

local notation "k" => WideE.AlgebraicComplex
local notation "A[" H "]" => exponentialSubgroupAlgebra H

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
/-- Domain-valued base changes of arbitrary finite exponential lattice inclusions
are reduced. The freely added Laurent variables preserve the domain, before the
finite-index extension with reduced generic fiber. -/
theorem exponentialLattice_hasReducedDomainBaseChange
    {H J : AddSubgroup k} (h : H ≤ J) (hJ : J.FG) :
    letI : Algebra A[H] A[J] := exponentialSubgroupExtension h
    HasReducedDomainBaseChange.{0, v} A[H] A[J] := by
  obtain ⟨D, hHD, hDJ, σ, _, e, he, ht⟩ := exists_splitIntermediateExponents h hJ
  let R : Type := A[H]
  let A : Type := A[D]
  let S : Type := A[J]
  letI : Algebra R A := exponentialSubgroupExtension hHD
  letI : Algebra A S := exponentialSubgroupExtension hDJ
  letI : Algebra R S := exponentialSubgroupExtension h
  letI : IsScalarTower R A S := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    exact Subtype.ext rfl
  let eA : A ≃ₐ[R] AddMonoidAlgebra R (σ →₀ ℤ) := exponentialSplitStageAlgEquiv hHD e he
  have hA : HasReducedDomainBaseChange.{0, v} A S := by
    intro B _ _ _
    exact isReduced_exponentialLatticeTensor_of_torsion hDJ hJ ht B
  exact hasReducedDomainBaseChange_of_splitTower (R := R) (A := A) (S := S) eA hA

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
/-- Principal prime fibers remain reduced on a base-changed finite exponential
lattice map. -/
theorem exponentialLattice_hasReducedPrincipalBaseChange
    {H J : AddSubgroup k} (h : H ≤ J) (hJ : J.FG) :
    letI : Algebra A[H] A[J] := exponentialSubgroupExtension h
    HasReducedPrincipalBaseChange.{0, v} A[H] A[J] :=
  letI : Algebra A[H] A[J] := exponentialSubgroupExtension h
  hasReducedPrincipalBaseChange_of_reducedDomainBaseChange
    (R := A[H]) (S := A[J]) (exponentialLattice_hasReducedDomainBaseChange h hJ)

end Lattice
end EValuesFactorization
