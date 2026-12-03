import EValuesFactorization.CartanRootTransport
import EValuesFactorization.RootPairingBasePullback
import WideE.PrincipalSl2

/-! The simple coroots and principal Cartan element transport with a chosen base. -/

namespace EValuesFactorization

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule WideE

variable {k L L' : Type*} [Field k] [CharZero k]
  [LieRing L] [LieAlgebra k L] [IsKilling k L] [FiniteDimensional k L]
  [LieRing L'] [LieAlgebra k L'] [IsKilling k L'] [FiniteDimensional k L']
  {C : LieSubalgebra k L} {C' : LieSubalgebra k L'}
  [C.IsCartanSubalgebra] [C'.IsCartanSubalgebra]
  [IsTriangularizable k C L] [IsTriangularizable k C' L']

variable (e : L ≃ₗ⁅k⁆ L') (eC : C ≃ₗ⁅k⁆ C')
  (he : ∀ z : C, e z.val = (eC z).val)

local notation "Φ" => LieAlgebra.IsKilling.rootSystem C
local notation "Φ'" => LieAlgebra.IsKilling.rootSystem C'
local notation "E" => cartanRootEquiv_of_lieEquiv e eC he

include he

private theorem cartanRootEquiv_dualMap_root (r : C.root) :
    eC.symm.toLinearEquiv.dualMap ((Φ).root r) = (Φ').root (E r) :=
  LinearMap.ext fun z => (cartanRootEquiv_weight_apply e eC he r z).symm

/-- Pull back the original root base to the transported Cartan. -/
def pullbackCartanBase (b : (Φ').Base) : (Φ).Base :=
  pullbackRootPairingBase E eC.symm.toLinearEquiv.dualMap eC.toLinearEquiv
    (cartanRootEquiv_dualMap_root e eC he) (cartanRootEquiv_coroot_apply e eC he) b

/-- The simple indices in the transported base identify with the original
simple indices. -/
def pullbackCartanBaseSupportEquiv (b : (Φ').Base) :
    (pullbackCartanBase e eC he b).support ≃ b.support :=
  pullbackRootPairingBaseSupportEquiv E eC.symm.toLinearEquiv.dualMap eC.toLinearEquiv
    (cartanRootEquiv_dualMap_root e eC he) (cartanRootEquiv_coroot_apply e eC he) b

@[simp]
theorem pullbackCartanBaseSupportEquiv_val (b : (Φ').Base)
    (i : (pullbackCartanBase e eC he b).support) :
    (pullbackCartanBaseSupportEquiv e eC he b i).val = E i.val :=
  rfl

/-- Each pulled-back simple coroot maps to the specified original simple coroot. -/
theorem pullbackCartanBase_coroot (b : (Φ').Base) (i : (pullbackCartanBase e eC he b).support) :
    eC ((Φ).coroot i.val) = (Φ').coroot (pullbackCartanBaseSupportEquiv e eC he b i).val :=
  cartanRootEquiv_coroot_apply e eC he i.val

set_option maxHeartbeats 1300000 in
/-- The principal Cartan element of the pulled-back base is the pullback of
the original principal Cartan element. -/
theorem pullbackCartanBase_principalCartanElement (b : (Φ').Base) :
    eC (principalCartanElement (pullbackCartanBase e eC he b)) = principalCartanElement b := by
  let b₀ := pullbackCartanBase e eC he b
  let s := pullbackCartanBaseSupportEquiv e eC he b
  change eC (principalCartanElement b₀) = principalCartanElement b
  apply Module.eval_apply_injective k
  apply b.toWeightBasis.ext
  intro i
  have hBasis : b.toWeightBasis i = (Φ').root i.val := by
    rw [RootPairing.Base.toWeightBasis, Basis.mk_apply]
  rw [hBasis]
  change (Φ').root i.val (eC (principalCartanElement b₀)) = (Φ').root i.val (principalCartanElement b)
  let i₀ := s.symm i
  have hIndex : E i₀.val = i.val := congrArg Subtype.val (s.apply_symm_apply i)
  have hEval := cartanRootEquiv_weight_apply e eC he i₀.val (eC (principalCartanElement b₀))
  rw [hIndex, eC.symm_apply_apply, principalCartanElement_simpleRoot b₀ i₀] at hEval
  rw [hEval, principalCartanElement_simpleRoot b i]

end

end EValuesFactorization
