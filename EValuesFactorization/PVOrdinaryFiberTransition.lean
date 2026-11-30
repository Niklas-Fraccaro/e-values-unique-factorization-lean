import EValuesFactorization.PVTransition
import EValuesFactorization.PVConstantsTorsor
import EValuesFactorization.CoherentTorsorCharts
import Mathlib.RingTheory.TensorProduct.Quotient

/-! The PV constant transition is the actual marked-fiber transition in
the charts of compatible algebraic points. -/

noncomputable section

open scoped TensorProduct
open StrictEUnit

namespace EValuesFactorization

attribute [local instance 2000] Algebra.toModule Subalgebra.toCommRing

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 75000

universe u

section MarkedFibers

variable {k B S T : Type*} [Field k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T] [Algebra B S] [Algebra B T]
  [IsScalarTower k B S] [IsScalarTower k B T]
  (p : B →ₐ[k] k)

/-- A map over the base induces the literal tensor map on the fiber at the chosen point. -/
def markedFiberMap (f : S →ₐ[B] T) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (k ⊗[B] S) →ₐ[k] (k ⊗[B] T) :=
  letI : Algebra B k := p.toRingHom.toAlgebra
  Algebra.TensorProduct.map (AlgHom.id k k) f

/-- A point of the total algebra over the base point gives a point of its tensor fiber. -/
def markedFiberPointOfLift (s : S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (k ⊗[B] S) →ₐ[k] k := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  let liftPoint : S →ₐ[B] k :=
    { s.toRingHom with commutes' := DFunLike.congr_fun hs }
  exact (WideE.componentSections B k S).symm liftPoint

@[simp] theorem markedFiberPointOfLift_tmul (s : S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p) (a : k) (x : S) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    markedFiberPointOfLift p s hs (a ⊗ₜ[B] x) = a * s x := rfl

/-- Compatibility of total-algebra points descends to compatibility of their fiber points. -/
theorem markedFiberPointOfLift_natural (f : S →ₐ[B] T) (s : S →ₐ[k] k) (t : T →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p)
    (ht : t.comp (IsScalarTower.toAlgHom k B T) = p)
    (hst : t.comp (f.restrictScalars k) = s) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (markedFiberPointOfLift p t ht).comp (markedFiberMap p f) = markedFiberPointOfLift p s hs := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  apply Algebra.TensorProduct.ext'
  intro a x
  change a * t (f x) = a * s x
  exact congrArg (fun z : k => a * z) (DFunLike.congr_fun hst x)

/-- The defining ideal of an ordinary fiber is the extended kernel of its base point. -/
def markedFiberIdeal (U : Type*) [CommRing U] [Algebra B U] : Ideal U :=
  (RingHom.ker p.toRingHom).map (algebraMap B U)

private def markedFiberResidueEquiv :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (B ⧸ RingHom.ker p.toRingHom) ≃ₐ[B] k := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  have hp : Function.Surjective p := fun c => ⟨algebraMap k B c, p.commutes c⟩
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := p) hp
  refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ?_
  intro b
  change e (Ideal.Quotient.mk _ b) = p b
  rfl

/-- Identify the ordinary quotient fiber with its literal tensor presentation. -/
def markedFiberQuotientEquiv (U : Type*) [CommRing U] [Algebra B U] [Algebra k U]
    [IsScalarTower k B U] :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (U ⧸ markedFiberIdeal p U) ≃ₐ[k] k ⊗[B] U := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algHom p
  let I := RingHom.ker p.toRingHom
  let a := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot U I).restrictScalars k
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[B] U) (markedFiberResidueEquiv p)
  exact a.trans ((b.trans (Algebra.TensorProduct.comm B U k)).restrictScalars k)

@[simp] theorem markedFiberQuotientEquiv_mk (U : Type*) [CommRing U] [Algebra B U]
    [Algebra k U] [IsScalarTower k B U] (u : U) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    markedFiberQuotientEquiv p U (Ideal.Quotient.mk (markedFiberIdeal p U) u) =
      (1 : k) ⊗ₜ[B] u := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  let I := RingHom.ker p.toRingHom
  let e := markedFiberResidueEquiv p
  change Algebra.TensorProduct.comm B U k
    (Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[B] U) e
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot U I (Ideal.Quotient.mk _ u))) = _
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
  try rfl

/-- A map of stages descends to their ordinary quotient fibers. -/
def markedFiberQuotientMap (f : S →ₐ[B] T) :
    (S ⧸ markedFiberIdeal p S) →ₐ[k] (T ⧸ markedFiberIdeal p T) :=
  Ideal.quotientMapₐ (markedFiberIdeal p T) (f.restrictScalars k) (by
    rw [markedFiberIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    change f (algebraMap B S b) ∈ markedFiberIdeal p T
    rw [f.commutes]
    exact Ideal.mem_map_of_mem (algebraMap B T) hb)

/-- The ordinary quotient and tensor maps describe the same transition. -/
theorem markedFiberQuotientEquiv_natural (f : S →ₐ[B] T) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (markedFiberQuotientEquiv p T).toAlgHom.comp (markedFiberQuotientMap p f) =
      (markedFiberMap p f).comp (markedFiberQuotientEquiv p S).toAlgHom := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  apply AlgHom.ext
  intro x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change markedFiberQuotientEquiv p T (Ideal.Quotient.mk _ (f s)) =
    markedFiberMap p f (markedFiberQuotientEquiv p S (Ideal.Quotient.mk _ s))
  rw [markedFiberQuotientEquiv_mk, markedFiberQuotientEquiv_mk]
  rfl

end MarkedFibers

section MarkedCharts

variable {k B S T H J : Type u} [Field k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T] [Algebra B S] [Algebra B T]
  [IsScalarTower k B S] [IsScalarTower k B T]
  [CommRing H] [CommRing J] [HopfAlgebra k H] [HopfAlgebra k J]
  (p : B →ₐ[k] k)

/-- The chart of the base-changed torsor through the indicated lifted point. -/
def markedTorsorChartOfLift (X : WideE.AffineHopfTorsor k B S H) (s : S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (k ⊗[B] S) ≃ₐ[k] H := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algHom p
  exact affineTorsorChartOfPoint (X.baseChange (A := k)) (markedFiberPointOfLift p s hs)

/-- The class of a total-algebra element in the pointed fiber chart is
its coaction evaluated at the specified lifted point. -/
theorem markedTorsorChartOfLift_includeRight
    (X : WideE.AffineHopfTorsor k B S H) (s : S →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p) (x : S) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    markedTorsorChartOfLift p X s hs ((1 : k) ⊗ₜ[B] x) =
      pointTensorEval s H (X.coaction x) := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algHom p
  let q := markedFiberPointOfLift p s hs
  let e := fiberMixedAssoc (k := k) (B := B) (A := k) (R := S) (H := H)
  change pointTensorEval q H (e.symm ((1 : k) ⊗ₜ[B] X.coaction x)) =
    pointTensorEval s H (X.coaction x)
  generalize X.coaction x = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, TypedMaps.algEquiv_zero, TypedMaps.algHom_zero]
  | add v w hv hw =>
    simp only [TensorProduct.tmul_add, TypedMaps.algEquiv_add, TypedMaps.algHom_add, hv, hw]
  | tmul b h =>
    change pointTensorEval q H (((1 : k) ⊗ₜ[B] b) ⊗ₜ[k] h) = pointTensorEval s H (b ⊗ₜ[k] h)
    simp only [pointTensorEval_tmul, q, markedFiberPointOfLift_tmul, one_mul]

/-- The square of charts at compatible lifted points commutes with an equivariant
map of relative affine torsors. -/
theorem markedTorsorChartOfLift_natural
    (X : WideE.AffineHopfTorsor k B S H) (Y : WideE.AffineHopfTorsor k B T J)
    (f : S →ₐ[B] T) (j : H →ₐ[k] J)
    (hcoaction : Y.coaction.comp f = (Algebra.TensorProduct.map f j).comp X.coaction)
    (s : S →ₐ[k] k) (t : T →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p)
    (ht : t.comp (IsScalarTower.toAlgHom k B T) = p)
    (hst : t.comp (f.restrictScalars k) = s) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    (markedTorsorChartOfLift p Y t ht).toAlgHom.comp (markedFiberMap p f) =
      j.comp (markedTorsorChartOfLift p X s hs).toAlgHom := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI : IsScalarTower k B k := IsScalarTower.of_algHom p
  exact affineTorsorChartOfPoint_natural (X.baseChange (A := k)) (Y.baseChange (A := k))
    (markedFiberMap p f) j (coactionBaseChange_natural (A := k) X.coaction Y.coaction f j hcoaction)
    (markedFiberPointOfLift p s hs) (markedFiberPointOfLift p t ht)
    (markedFiberPointOfLift_natural p f s t hs ht hst)

end MarkedCharts

section PV

variable {k B S T : Type u} [Field k] [CommRing B] [CommRing S] [CommRing T]
  [Algebra k B] [Algebra k S] [Algebra k T] [Algebra B S] [Algebra B T]
  [IsScalarTower k B S] [IsScalarTower k B T] [Nontrivial S] [Nontrivial T]
  (dB : Derivation k B B) (dS : Derivation k S S) (dT : Derivation k T T)
  (hdS : ∀ b, dS (algebraMap B S b) = algebraMap B S (dB b))
  (hdT : ∀ b, dT (algebraMap B T b) = algebraMap B T (dB b))
  (hMS : Function.Bijective (pvConstantMultiplication dB dS hdS))
  (hMT : Function.Bijective (pvConstantMultiplication dB dT hdT))
  (hCS : ∀ s, dS s = 0 → ∃ c : k, algebraMap k S c = s)
  (hCT : ∀ t, dT t = 0 → ∃ c : k, algebraMap k T c = t)
  (hFS : Module.FaithfullyFlat B S) (hFT : Module.FaithfullyFlat B T)
  (hGS : Algebra.FiniteType k (pvConstantAlgebra dB dS hdS))
  (hGT : Algebra.FiniteType k (pvConstantAlgebra dB dT hdT))
  (f : S →ₐ[B] T) (hdf : ∀ s, dT (f s) = f (dS s))

local notation "H" => pvConstantAlgebra dB dS hdS
local notation "J" => pvConstantAlgebra dB dT hdT
local notation "X" => pvConstantsTorsor dB dS hdS hMS hCS hFS hGS
local notation "Y" => pvConstantsTorsor dB dT hdT hMT hCT hFT hGT

/-- The actual Hopf map on relative PV constants is the tensor-fiber transition
in the charts given by compatible lifted algebraic points. -/
theorem pvOrdinaryFiberChart_natural (p : B →ₐ[k] k) (s : S →ₐ[k] k) (t : T →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B S) = p)
    (ht : t.comp (IsScalarTower.toAlgHom k B T) = p)
    (hst : t.comp (f.restrictScalars k) = s) :
    letI : Algebra B k := p.toRingHom.toAlgebra
    letI := pvConstantHopfAlgebra dB dS hdS hMS hCS
    letI := pvConstantHopfAlgebra dB dT hdT hMT hCT
    (markedTorsorChartOfLift p Y t ht).toAlgHom.comp (markedFiberMap p f) =
      (pvConstantBialgMap dB dS dT hdS hdT f hdf hMS hMT hCS hCT : H →ₐ[k] J).comp
        (markedTorsorChartOfLift p X s hs).toAlgHom := by
  letI : Algebra B k := p.toRingHom.toAlgebra
  letI := pvConstantHopfAlgebra dB dS hdS hMS hCS
  letI := pvConstantHopfAlgebra dB dT hdT hMT hCT
  exact markedTorsorChartOfLift_natural p X Y f
    (pvConstantBialgMap dB dS dT hdS hdT f hdf hMS hMT hCS hCT : H →ₐ[k] J)
    (pvConstantMap_coaction dB dS dT hdS hdT f hdf hMS hMT) s t hs ht hst

end PV

end EValuesFactorization
