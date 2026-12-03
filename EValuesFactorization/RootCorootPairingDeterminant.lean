import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! The simple roots and simple coroots give a nonsingular integer pairing matrix. -/

noncomputable section

namespace EValuesFactorization

open RootPairing

variable {k ι M N : Type*} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {P : RootSystem ι k M N}

local instance (b : P.Base) : Fintype b.support := Fintype.ofFinite _

/-- In the bases given by the simple roots and coroots, the perfect pairing is
the transpose of the Cartan matrix and has nonzero determinant. -/
theorem rootCorootPairing_det_ne_zero (b : P.Base) :
    (Matrix.of fun (i j : b.support) => P.pairing j i).det ≠ 0 := by
  let e := P.toPerfectPairing.toDualLeft.trans b.toCoweightBasis.dualBasis.equivFun
  have hM : LinearMap.toMatrix b.toWeightBasis (Pi.basisFun k b.support) e.toLinearMap =
      Matrix.of (fun (i j : b.support) => P.pairing j i) := by
    ext i j : 1
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change (b.toCoweightBasis.dualBasis.equivFun
        (P.toPerfectPairing.toDualLeft (b.toWeightBasis j))) i = P.pairing j i
    rw [Basis.dualBasis_equivFun, PerfectPairing.toDualLeft_apply]
    simp [RootPairing.Base.toCoweightBasis, RootPairing.Base.toWeightBasis, Basis.mk_apply]
    exact P.toRootPairing.root_coroot_eq_pairing j i
  exact hM ▸ (e.isUnit_det b.toWeightBasis (Pi.basisFun k b.support)).ne_zero

end EValuesFactorization
