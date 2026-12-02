import EValuesFactorization.WidePVActualFiber
import EValuesFactorization.RamifiedMarkedPoint

/-! Numerical points and their common ramified realizations. -/

namespace EValuesFactorization

noncomputable section

open WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "kL" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)
local notation "R₀" => LaurentPolynomial k₀
local notation "A₀" => subfieldEntireFunctionAlgebra kL

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower
attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction
  wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure
attribute [local instance 3600] wideBaseChangeRightAlgebra wideBaseChangeRightModule wideBaseChangeRightAction

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : BroadArithmeticFrame ι} {G : BroadArithmeticFrame κ}
  {Y : Matrix ι ι A₀} {Z : Matrix κ κ A₀}
  (P : RamifiedFundamental F Y) (U : RamifiedFundamental G Z)

local notation "S₀" => (wideFrobeniusAlgebra F : Type)
local notation "T₀" => (wideFrobeniusAlgebra G : Type)
local notation "V" => wideStageValues
local notation "Q" => RamifiedLogBase k₀
local notation "S" => RamifiedRelativeStage k₀
local notation "I" => ramifiedOrdinaryFiberIdeal k₀

local instance (priority := 4000) wideActualFiberPointNonAssocRing
    (D : Subalgebra R₀ WidePunctured) (q : ℕ) : NonAssocRing (S q D) :=
  (wideCommonTensorRing D q).toNonAssocRing

/-- A point of a numerical algebra gives a point of the literal relative tensor. -/
def widePVActualValuePoint (p : V (wideFrobeniusAlgebra F) →ₐ[k₀] k₀) :
    S P.degree S₀ →ₐ[k₀] k₀ :=
  p.comp ((widePVActualFiberValueEquiv P).toAlgHom.comp (Ideal.Quotient.mkₐ k₀ (I P.degree S₀)))

theorem widePVActualValuePoint_over_base (p : V (wideFrobeniusAlgebra F) →ₐ[k₀] k₀) :
    (widePVActualValuePoint P p).comp (IsScalarTower.toAlgHom k₀ (Q P.degree) (S P.degree S₀)) =
      ramifiedLogMarkedPoint k₀ P.degree := by
  apply AlgHom.ext
  intro b
  let v := ramifiedLogMarkedPoint k₀ P.degree b
  have hb : b - algebraMap k₀ (Q P.degree) v ∈ ramifiedLogPointIdeal k₀ P.degree := by
    rw [← ramifiedLogMarkedPoint_ker]
    change ramifiedLogMarkedPoint k₀ P.degree (b - algebraMap k₀ (Q P.degree) v) = 0
    rw [map_sub, (ramifiedLogMarkedPoint k₀ P.degree).commutes]
    exact sub_self v
  have hq : Ideal.Quotient.mk (I P.degree S₀) (algebraMap (Q P.degree) (S P.degree S₀) b) =
      Ideal.Quotient.mk (I P.degree S₀) (algebraMap k₀ (S P.degree S₀) v) := by
    apply Ideal.Quotient.eq.mpr
    let m : Q P.degree →+* S P.degree S₀ := algebraMap (Q P.degree) (S P.degree S₀)
    have hv : algebraMap k₀ (S P.degree S₀) v = m (algebraMap k₀ (Q P.degree) v) :=
      IsScalarTower.algebraMap_apply k₀ (Q P.degree) (S P.degree S₀) v
    have hs : m (b - algebraMap k₀ (Q P.degree) v) = m b - m (algebraMap k₀ (Q P.degree) v) :=
      m.map_sub b (algebraMap k₀ (Q P.degree) v)
    change m b - algebraMap k₀ (S P.degree S₀) v ∈ I P.degree S₀
    rw [hv, ← hs]
    exact Ideal.mem_map_of_mem m hb
  change (p.comp (widePVActualFiberValueEquiv P).toAlgHom) (Ideal.Quotient.mk _
    (algebraMap (Q P.degree) (S P.degree S₀) b)) = v
  rw [hq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
  rfl

theorem widePVActualValuePoint_prefactor (p : V (wideFrobeniusAlgebra F) →ₐ[k₀] k₀) (s : S₀) :
    widePVActualValuePoint P p (s ⊗ₜ[R₀] (1 : Q P.degree)) =
      p ⟨wideStageEvaluation (wideFrobeniusAlgebra F) s, ⟨s.val, s.property, rfl⟩⟩ :=
  congrArg p (widePVActualFiberValueEquiv_prefactor P s)

/-- Compatible numerical points give compatible marked points at the common degree. -/
theorem widePVActualValuePoint_refine_compatible
    (h : wideFrobeniusAlgebra F ≤ wideFrobeniusAlgebra G) {r : ℕ}
    (hpr : P.degree ∣ r) (hqr : U.degree ∣ r)
    (p : V (wideFrobeniusAlgebra F) →ₐ[k₀] k₀) (t : V (wideFrobeniusAlgebra G) →ₐ[k₀] k₀)
    (ht : t.comp (Subalgebra.inclusion (wideStageValues_mono h)) = p) :
    (ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint U t) (widePVActualValuePoint_over_base U t) hqr).comp
        ((ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion h)).restrictScalars k₀) =
      ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint P p) (widePVActualValuePoint_over_base P p) hpr := by
  let a : S r S₀ →ₐ[k₀] k₀ :=
    (ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint U t) (widePVActualValuePoint_over_base U t) hqr).comp
      ((ramifiedRelativeSameBaseMap k₀ (q := r) (Subalgebra.inclusion h)).restrictScalars k₀)
  let c : S r S₀ →ₐ[k₀] k₀ :=
    ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint P p) (widePVActualValuePoint_over_base P p) hpr
  change a = c
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact (TypedMaps.algHom_zero a).trans (TypedMaps.algHom_zero c).symm
  | add x y hx hy =>
    exact (TypedMaps.algHom_add a x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (TypedMaps.algHom_add c x y).symm)
  | tmul s b =>
    change ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint U t) (widePVActualValuePoint_over_base U t) hqr
          (Subalgebra.inclusion h s ⊗ₜ[R₀] b) =
        ramifiedMarkedPoint_refine k₀ (widePVActualValuePoint P p) (widePVActualValuePoint_over_base P p) hpr
          (s ⊗ₜ[R₀] b)
    rw [ramifiedMarkedPoint_refine_tmul, ramifiedMarkedPoint_refine_tmul,
      widePVActualValuePoint_prefactor, widePVActualValuePoint_prefactor]
    exact congrArg (ramifiedLogMarkedPoint k₀ r b * ·) (DFunLike.congr_fun ht
      ⟨wideStageEvaluation (wideFrobeniusAlgebra F) s, ⟨s.val, s.property, rfl⟩⟩)

end

end EValuesFactorization
