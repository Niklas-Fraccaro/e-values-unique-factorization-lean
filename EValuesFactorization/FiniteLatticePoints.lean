import EValuesFactorization.FiniteLatticeAlgebraExtension
import EValuesFactorization.IntegralExtensionPoints

/-! Points of a split torus lift along a finite lattice enlargement. -/

noncomputable section

namespace EValuesFactorization

variable {k G H : Type*} [Field k] [IsAlgClosed k] [AddCommGroup G] [AddCommGroup H]
  [Algebra.FiniteType k (AddMonoidAlgebra k H)]

/-- Every torus point has a lift to the larger torus over algebraically closed coefficients. -/
theorem exists_torusPointLift_of_finiteLatticeQuotient (i : G →+ H) (hi : Function.Injective i)
    [Finite (H ⧸ i.range)] (p : AddMonoidAlgebra k G →ₐ[k] k) :
    ∃ q : AddMonoidAlgebra k H →ₐ[k] k, q.comp (AddMonoidAlgebra.mapDomainAlgHom k k i) = p := by
  let f := AddMonoidAlgebra.mapDomainAlgHom k k i
  have hf : Function.Injective f := Finsupp.mapDomain_injective hi
  apply exists_kPoint_lift_of_injective_integral f hf _ p
  letI : Algebra (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) := f.toRingHom.toAlgebra
  letI : Module.Finite (AddMonoidAlgebra k G) (AddMonoidAlgebra k H) :=
    finite_addMonoidAlgebra_of_finite_latticeQuotient i hi
  infer_instance

end EValuesFactorization
