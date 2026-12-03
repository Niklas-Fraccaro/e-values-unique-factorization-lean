import WideE.AffineGroupQuotient
import WideE.FiniteDescent
import WideE.HopfKernelTorsor
import Mathlib.RingTheory.TensorProduct.Finite

/-! A dominant affine group map with finite identity fiber is finite. -/

namespace EValuesFactorization

noncomputable section

open Function WideE
open scoped TensorProduct

universe u

variable {k Q H : Type u} [Field k] [IsAlgClosed k]
  [CommRing Q] [HopfAlgebra k Q] [Algebra.FiniteType k Q]
  [CommRing H] [HopfAlgebra k H] [IsDomain H] [Algebra.FiniteType k H]

/-- In the regular torsor chart a finite identity fiber makes the
base-changed coordinate ring finite. Faithfully flat descent gives finiteness
of the same Hopf map. -/
theorem finite_of_finiteHopfKernel
    (q : Q →ₐc[k] H) (hq : Injective q)
    [Module.Finite k (H ⧸ hopfKernelIdeal q)] :
    (q : Q →ₐ[k] H).toRingHom.Finite := by
  let V := H ⧸ hopfKernelIdeal q
  letI : HopfAlgebra k V := (hopfKernelIdeal_isHopf q).quotientHopf
  letI : Algebra Q H := (q : Q →ₐ[k] H).toRingHom.toAlgebra
  letI : IsScalarTower k Q H := IsScalarTower.of_algHom (q : Q →ₐ[k] H)
  letI : Module.FaithfullyFlat Q H := affineGroupQuotient_faithfullyFlat q hq
  let T := regularKernelTorsor q (inferInstance : Module.FaithfullyFlat Q H)
  let e : (H ⊗[k] V) ≃ₗ[H] (H ⊗[Q] H) := T.chart.toLinearEquiv
  letI : Module.Finite H (H ⊗[Q] H) := Module.Finite.equiv e
  exact finite_of_faithfullyFlat_tensor (R := Q) (S := H) (M := H)

end

end EValuesFactorization
