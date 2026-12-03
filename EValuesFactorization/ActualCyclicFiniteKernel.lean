import EValuesFactorization.AffineCoverKernelTorsor
import EValuesFactorization.CentralKummerProductAbelian
import EValuesFactorization.AbsoluteDeckPointAction
import WideE.FiniteDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The finite abelian upper covering torsor uses the actual absolute coaction. -/

noncomputable section

namespace EValuesFactorization

open WideE LaurentPolynomial
open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule

universe u

variable {k B A J H G₀ G₁ : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing B] [CommRing A] [CommRing J] [CommRing H] [CommRing G₀] [CommRing G₁]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  [HopfAlgebra k J] [HopfAlgebra k H] [HopfAlgebra k G₀] [HopfAlgebra k G₁] [IsDomain H]

local notation "R" => LaurentPolynomial k
local notation "S" => R ⊗[k] H
local notation "M" => Algebra.TensorProduct.map

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The kernel torsor of the actual upper absolute Hopf map is finite
abelian. Its coaction acts on the same upper ring used by the connected
frame and still lies over the original marked lower product. -/
theorem exists_actualCyclicFiniteKernel
    [Algebra B S] [IsScalarTower k B S]
    (T : AffineHopfTorsor k B A G₀) (U : AffineHopfTorsor k B S G₁)
    (j : J →ₐc[k] H) (hFinite : (j : J →ₐ[k] H).toRingHom.Finite)
    {e : ℕ} (he : 0 < e) (p : A ≃ₐ[k] R ⊗[k] J)
    (f : A →ₐ[B] S)
    (hf : f.restrictScalars k = (M (kummerAlgHom k e) (j : J →ₐ[k] H)).comp p.toAlgHom)
    (g : G₀ →ₐc[k] G₁)
    (hEquiv : ∀ a, U.coaction (f a) = M (f.restrictScalars k) (g : G₀ →ₐ[k] G₁) (T.coaction a))
    (hFin : letI : Algebra A S := f.toRingHom.toAlgebra; Module.Finite A S)
    (hFlat : letI : Algebra A S := f.toRingHom.toAlgebra; Module.FaithfullyFlat A S) :
    let K := G₁ ⧸ hopfKernelIdeal g
    letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf g).quotientHopf
    letI : Algebra A S := f.toRingHom.toAlgebra
    letI : IsScalarTower k A S := IsScalarTower.of_algHom (f.restrictScalars k)
    Module.Finite k K ∧ (∀ a b : K →ₐ[k] k, hopfPointMul a b = hopfPointMul b a) ∧
      ∃ V : AffineHopfTorsor k A S K, ∀ b,
        V.coaction b = M (AlgHom.id k S) (Ideal.Quotient.mkₐ k (hopfKernelIdeal g)) (U.coaction b) := by
  intro K
  letI : HopfAlgebra k K := (hopfKernelIdeal_isHopf g).quotientHopf
  letI : Algebra A S := f.toRingHom.toAlgebra
  letI : IsScalarTower k A S := IsScalarTower.of_algHom (f.restrictScalars k)
  letI : Module.Finite A S := hFin
  letI : IsDomain S := centralKummerProduct_isDomain H
  letI : Module.FaithfullyFlat k S := inferInstance
  obtain ⟨V, hV⟩ := exists_affineCoverKernelTorsor T U f g hEquiv hFlat
  have hK : Module.Finite k K := by
    letI : Module S (S ⊗[k] K) := TensorProduct.leftModule
    letI : Module S (S ⊗[A] S) := TensorProduct.leftModule
    letI : Module.Finite S (S ⊗[k] K) := Module.Finite.equiv V.chart.symm.toLinearEquiv
    exact finite_of_faithfullyFlat_tensor («S» := S)
  refine ⟨hK, fun a b => ?_, V, hV⟩
  let E := affineTorsorPointEndomorphism V
  let u := (E a).restrictScalars k
  let v := (E b).restrictScalars k
  have hFix (w : S →ₐ[A] S) :
      (w.restrictScalars k).comp (M (kummerAlgHom k e) (j : J →ₐ[k] H)) =
        M (kummerAlgHom k e) (j : J →ₐ[k] H) := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := p.surjective x
    have hFy : f y = M (kummerAlgHom k e) (j : J →ₐ[k] H) (p y) := AlgHom.congr_fun hf y
    change w (M (kummerAlgHom k e) (j : J →ₐ[k] H) (p y)) = _
    exact (congrArg w hFy.symm).trans ((w.commutes y).trans hFy)
  have hComm := centralKummerProduct_endomorphisms_commute j hFinite he u v (hFix (E a)) (hFix (E b))
  letI : Group (K →ₐ[k] k) := hopfPointGroup
  apply affineTorsorPointEndomorphism_injective V
  rw [show hopfPointMul a b = a * b from rfl, show hopfPointMul b a = b * a from rfl, map_mul, map_mul]
  exact AlgHom.ext fun x => AlgHom.congr_fun hComm x

end EValuesFactorization
