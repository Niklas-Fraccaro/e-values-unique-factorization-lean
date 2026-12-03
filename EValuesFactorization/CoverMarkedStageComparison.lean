import EValuesFactorization.PVCommonDegreeMarkedFiber

/-! Marked fibers of an explicit common-degree comparison. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

universe u

section CommonDegree

variable (k : Type u) [Field k] [CharZero k] {p q r : ℕ}
  {S T H J : Type u} [CommRing S] [CommRing T]
  [Algebra (LaurentPolynomial k) S] [Algebra (LaurentPolynomial k) T]
  [Algebra k S] [Algebra k T]
  [IsScalarTower k (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) T]
  [CommRing H] [CommRing J] [HopfAlgebra k H] [HopfAlgebra k J]
  [Nontrivial (RamifiedRelativeStage k r S)] [Nontrivial (RamifiedRelativeStage k r T)]
  (hpr : p ∣ r) (hqr : q ∣ r) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
  (dS : Derivation k S S) (dT : Derivation k T T)
  (hdS : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))
  (hdT : ∀ a, dT (algebraMap (LaurentPolynomial k) T a) =
    algebraMap (LaurentPolynomial k) T (WideE.laurentEulerDerivation a))

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "I" => ramifiedOrdinaryFiberIdeal k
local notation "b" => ramifiedLogMarkedPoint k r
local notation "δSp" => ramifiedRelativeStageEulerDerivation k hp dS hdS
local notation "δTq" => ramifiedRelativeStageEulerDerivation k hq dT hdT
local notation "δSr" => ramifiedRelativeStageEulerDerivation k hr dS hdS
local notation "δTr" => ramifiedRelativeStageEulerDerivation k hr dT hdT
local notation "δQr" => ramifiedLogEulerDerivation k r
local notation "hSr" => ramifiedRelativeStageEulerDerivation_right k hr dS hdS
local notation "hTr" => ramifiedRelativeStageEulerDerivation_right k hr dT hdT
local notation "iS" => AlgHom.restrictScalars k (ramifiedRelativeStageRefinement k hpr (AlgHom.id R S))
local notation "iT" => AlgHom.restrictScalars k (ramifiedRelativeStageRefinement k hqr (AlgHom.id R T))

set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- The given comparisons with the common degree act in the marked charts
through their canonical PV constant map. -/
theorem ramifiedCommonDegreeMarkedChart_eq_of_coordinateEquivs
    (X : WideE.AffineHopfTorsor k (Q p) (P p S) H)
    (Y : WideE.AffineHopfTorsor k (Q q) (P q T) J)
    (cS : ∀ u : P r S, δSr u = 0 → ∃ c : k, algebraMap k (P r S) c = u)
    (cT : ∀ v : P r T, δTr v = 0 → ∃ c : k, algebraMap k (P r T) c = v)
    (mS : Function.Bijective (pvConstantMultiplication δQr δSr hSr))
    (mT : Function.Bijective (pvConstantMultiplication δQr δTr hTr))
    (jS : letI := pvConstantHopfAlgebra δQr δSr hSr mS cS
      H ≃ₐc[k] pvConstantAlgebra δQr δSr hSr)
    (jT : letI := pvConstantHopfAlgebra δQr δTr hTr mT cT
      J ≃ₐc[k] pvConstantAlgebra δQr δTr hTr)
    (hjS : letI := pvConstantHopfAlgebra δQr δSr hSr mS cS
      letI := ramifiedRefinementAlgebra k hpr
      ∀ a : H, (jS a : P r S ⊗[Q r] P r S) =
        Algebra.TensorProduct.congr (ramifiedRelativeBaseChangeEquiv k hpr (S := S))
          (ramifiedRelativeBaseChangeEquiv k hpr (S := S))
          ((algebraTensorBaseChangeEquiv (k := Q p) (Q r) (P p S) (P p S)).symm
            ((1 : Q r) ⊗ₜ[Q p] X.chart ((1 : P p S) ⊗ₜ[k] a))))
    (hjT : letI := pvConstantHopfAlgebra δQr δTr hTr mT cT
      letI := ramifiedRefinementAlgebra k hqr
      ∀ a : J, (jT a : P r T ⊗[Q r] P r T) =
        Algebra.TensorProduct.congr (ramifiedRelativeBaseChangeEquiv k hqr (S := T))
          (ramifiedRelativeBaseChangeEquiv k hqr (S := T))
          ((algebraTensorBaseChangeEquiv (k := Q q) (Q r) (P q T) (P q T)).symm
            ((1 : Q r) ⊗ₜ[Q q] Y.chart ((1 : P q T) ⊗ₜ[k] a))))
    (f : P r S →ₐ[Q r] P r T) (hf : ∀ u, δTr (f u) = f (δSr u)) :
    letI := pvConstantHopfAlgebra δQr δSr hSr mS cS
    letI := pvConstantHopfAlgebra δQr δTr hTr mT cT
      ∀ (s : P r S →ₐ[k] k) (t : P r T →ₐ[k] k)
        (hs : s.comp (IsScalarTower.toAlgHom k (Q r) (P r S)) = b)
        (ht : t.comp (IsScalarTower.toAlgHom k (Q r) (P r T)) = b),
        t.comp (f.restrictScalars k) = s → ∀ x : P p S ⧸ I p S,
          ramifiedMarkedOrdinaryFiberChart k Y (t.comp iT) (ramifiedMarkedPoint_pullback k hqr t ht)
              (ramifiedOrdinaryFiberMapOfCommonDegree k hpr hqr f x) =
            jT.symm (pvConstantBialgMap δQr δSr δTr hSr hTr f hf mS mT cS cT
              (jS (ramifiedMarkedOrdinaryFiberChart k X (s.comp iS)
                (ramifiedMarkedPoint_pullback k hpr s hs) x))) := by
  letI := pvConstantHopfAlgebra δQr δSr hSr mS cS
  letI := pvConstantHopfAlgebra δQr δTr hTr mT cT
  let Xr := ramifiedRefinedPVTorsor k hpr hr dS hdS X mS cS jS.toAlgEquiv
  let Yr := ramifiedRefinedPVTorsor k hqr hr dT hdT Y mT cT jT.toAlgEquiv
  letI := Xr.faithfullyFlat
  letI := Yr.faithfullyFlat
  let g := pvConstantBialgMap δQr δSr δTr hSr hTr f hf mS mT cS cT
  intro s t hs ht hst
  let χS := ramifiedMarkedOrdinaryFiberChart k X (s.comp iS) (ramifiedMarkedPoint_pullback k hpr s hs)
  let χT := ramifiedMarkedOrdinaryFiberChart k Y (t.comp iT) (ramifiedMarkedPoint_pullback k hqr t ht)
  let χSr := ramifiedMarkedOrdinaryFiberChart k Xr s hs
  let χTr := ramifiedMarkedOrdinaryFiberChart k Yr t ht
  have hMiddle (z : P r S ⧸ I r S) :
      χTr (ramifiedMarkedOrdinaryFiberMap k f z) = g (χSr z) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change ramifiedMarkedOrdinaryFiberChart k Yr t ht (Ideal.Quotient.mk (I r T) (f a)) =
      g (ramifiedMarkedOrdinaryFiberChart k Xr s hs (Ideal.Quotient.mk (I r S) a))
    rw [ramifiedMarkedOrdinaryFiberChart_mk, ramifiedMarkedOrdinaryFiberChart_mk]
    exact pvOrdinaryFiberChart_natural_eval δQr δSr δTr hSr hTr mS mT cS cT
      Xr.faithfullyFlat Yr.faithfullyFlat Xr.group_finiteType Yr.group_finiteType f hf b s t hs ht hst a
  intro x
  let y := ramifiedOrdinaryFiberMapOfCommonDegree k hpr hqr f x
  let xr := ramifiedOrdinaryFiberRefinement k hpr (AlgHom.id R S) x
  have hSource : χSr xr = jS (χS x) :=
    ramifiedRefinedPVMarkedFiber_natural k hpr hr dS hdS X mS cS jS hjS s hs x
  have hTarget : χTr (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R T) y) = jT (χT y) :=
    ramifiedRefinedPVMarkedFiber_natural k hqr hr dT hdT Y mT cT jT hjT t ht y
  change χT y = jT.symm (g (jS (χS x)))
  apply jT.injective
  calc
    jT (χT y) = χTr (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R T) y) := hTarget.symm
    _ = χTr (ramifiedMarkedOrdinaryFiberMap k f xr) :=
      congrArg χTr (ramifiedOrdinaryFiberMapOfCommonDegree_refined k hpr hqr f x)
    _ = g (χSr xr) := hMiddle xr
    _ = g (jS (χS x)) := congrArg g hSource
    _ = jT (jT.symm (g (jS (χS x)))) := (jT.apply_symm_apply _).symm

end CommonDegree

end EValuesFactorization
