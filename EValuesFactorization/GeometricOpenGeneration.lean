import EValuesFactorization.BigCellGeneration
import WideE.AffineDominanceExtension
import WideE.HopfScalarExtension

/-! A principal open defined over the ground field generates the group over every algebraic closure. -/

noncomputable section

open WideE StrictEUnit
open scoped TensorProduct

namespace EValuesFactorization

variable {k H J : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.FiniteType k H] [Field J] [IsAlgClosed J] [Algebra k J]

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] [IsAlgClosed J] in
/-- Restriction of scalar-extended points preserves multiplication. -/
theorem scalarExtendedPoint_restrict_mul {V : Type*} [CommRing V] [Algebra J V] [Algebra k V]
    [IsScalarTower k J V] (p q : (J ⊗[k] H) →ₐ[J] V) :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    ((hopfPointMul p q).restrictScalars k).comp Algebra.TensorProduct.includeRight =
      hopfPointMul ((p.restrictScalars k).comp Algebra.TensorProduct.includeRight)
        ((q.restrictScalars k).comp Algebra.TensorProduct.includeRight) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  apply AlgHom.ext
  intro a
  change tensorPoint p q (baseChangeComul J ((1 : J) ⊗ₜ[k] a)) =
    tensorPoint ((p.restrictScalars k).comp Algebra.TensorProduct.includeRight)
      ((q.restrictScalars k).comp Algebra.TensorProduct.includeRight) (Coalgebra.comul (R := k) a)
  rw [baseChangeComul_tmul]
  generalize Coalgebra.comul (R := k) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x y =>
    rw [algebraTensorBaseChangeEquiv_symm_tmul, tensorPoint_tmul, tensorPoint_tmul]
    rfl

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] [IsAlgClosed J] in
/-- Restriction of the identity on the scalar-extended group is the original counit. -/
theorem scalarExtendedPoint_restrict_one :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    ((Bialgebra.counitAlgHom J (J ⊗[k] H)).restrictScalars k).comp
      Algebra.TensorProduct.includeRight = (hopfPointOne : H →ₐ[k] J) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  apply AlgHom.ext
  intro a
  change baseChangeCounit J ((1 : J) ⊗ₜ[k] a) = algebraMap k J (Coalgebra.counit (R := k) a)
  rw [baseChangeCounit_tmul, one_mul]

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] [IsAlgClosed J] in
/-- Points over the larger field are the points of the scalar-extended group,
with the same multiplication and identity. -/
def scalarExtendedPointMulEquiv :
    letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
    letI : Group ((J ⊗[k] H) →ₐ[J] J) := hopfPointGroup
    letI : Group (H →ₐ[k] J) := hopfPointGroup
    ((J ⊗[k] H) →ₐ[J] J) ≃* (H →ₐ[k] J) := by
  letI : HopfAlgebra J (J ⊗[k] H) := hopfScalarExtension J
  letI : Group ((J ⊗[k] H) →ₐ[J] J) := hopfPointGroup
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  let r : ((J ⊗[k] H) →ₐ[J] J) →* (H →ₐ[k] J) :=
    { toFun := fun p => (p.restrictScalars k).comp Algebra.TensorProduct.includeRight
      map_one' := scalarExtendedPoint_restrict_one
      map_mul' := scalarExtendedPoint_restrict_mul }
  apply MulEquiv.ofBijective r
  refine ⟨?_, fun p => ⟨scalarExtendPoint (A := J) p, AlgHom.ext fun x => scalarExtendPoint_one_tmul p x⟩⟩
  intro p q h
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    exact (p.commutes x).trans (q.commutes x).symm
  · exact h

/-- Over every algebraically closed coefficient field, each group point
is a quotient of two points in the indicated ground-field principal open. -/
theorem exists_mul_inv_of_principalOpen_over_extension {a : H} (ha : a ≠ 0) (g : H →ₐ[k] J) :
    letI : Group (H →ₐ[k] J) := hopfPointGroup
    ∃ p q : H →ₐ[k] J, p a ≠ 0 ∧ q a ≠ 0 ∧ g = p * q⁻¹ := by
  let R := J ⊗[k] H
  letI : HopfAlgebra J R := hopfScalarExtension J
  letI : IsDomain R := tensorProduct_isDomain_of_isAlgClosed
  letI : Algebra.FiniteType J R := Algebra.FiniteType.baseChange (R := k) J
  letI : Group (R →ₐ[J] J) := hopfPointGroup
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  let j : H →ₐ[k] R := Algebra.TensorProduct.includeRight
  let res := scalarExtendedPointMulEquiv (k := k) (H := H) (J := J)
  let g' := res.symm g
  have hg : res g' = g := res.apply_symm_apply g
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective (algebraMap k J).injective
  have hja : j a ≠ 0 := by simpa only [map_zero] using hj.ne ha
  obtain ⟨p, q, hp, hq, hh⟩ := exists_mul_inv_of_principalOpen hja g'
  refine ⟨res p, res q, hp, hq, ?_⟩
  rw [← hg, hh, map_mul, map_inv]

/-- A dominant word of points generates over each algebraically closed
coefficient field as soon as its image is contained in the subgroup. -/
theorem subgroup_eq_top_of_dominantPointFamily {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (f : H →ₐ[k] B) (hf : Function.Injective f) :
    letI : Group (H →ₐ[k] J) := hopfPointGroup
    ∀ S : Subgroup (H →ₐ[k] J), (∀ p : B →ₐ[k] J, p.comp f ∈ S) → S = ⊤ := by
  letI : Group (H →ₐ[k] J) := hopfPointGroup
  intro S hContained
  obtain ⟨d, hd, hLift⟩ := exists_principal_open_lift_to_algClosed f hf
  have hOpen (p : H →ₐ[k] J) (hp : p d ≠ 0) : p ∈ S := by
    obtain ⟨q, hq⟩ := hLift J p hp
    rw [← hq]
    exact hContained q
  apply top_unique
  intro p _
  obtain ⟨q, r, hq, hr, hp⟩ := exists_mul_inv_of_principalOpen_over_extension hd p
  rw [hp]
  exact S.mul_mem (hOpen q hq) (S.inv_mem (hOpen r hr))

end EValuesFactorization
