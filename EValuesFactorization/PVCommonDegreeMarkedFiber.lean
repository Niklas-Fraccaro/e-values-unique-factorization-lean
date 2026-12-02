import EValuesFactorization.PVRefinedMarkedFiber

/-! Marked ordinary fibers compare over a common ramification degree. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

set_option maxRecDepth 4096

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

section FiberMaps

variable (k : Type u) [Field k] {p q r : ℕ} {S T : Type u}
  [CommRing S] [CommRing T]
  [Algebra (LaurentPolynomial k) S] [Algebra (LaurentPolynomial k) T]
  [Algebra k S] [Algebra k T]
  [IsScalarTower k (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) T]

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k
local notation "I" => ramifiedOrdinaryFiberIdeal k

/-- A map over the common ramified base descends to the literal ordinary quotient. -/
def ramifiedMarkedOrdinaryFiberMap (f : P r S →ₐ[Q r] P r T) :
    (P r S ⧸ I r S) →ₐ[k] (P r T ⧸ I r T) :=
  Ideal.quotientMapₐ (I r T) (f.restrictScalars k) (by
    rw [ramifiedOrdinaryFiberIdeal, Ideal.map_le_iff_le_comap]
    intro b hb
    change f (algebraMap (Q r) (P r S) b) ∈ I r T
    rw [f.commutes]
    exact Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight («R» := R) (A := T)).toRingHom hb)

/-- A change of ramification at a fixed prefactor is an ordinary fiber equivalence. -/
def ramifiedOrdinaryFiberRefinementEquiv (hqr : q ∣ r) :
    (P q S ⧸ I q S) ≃ₐ[k] (P r S ⧸ I r S) :=
  AlgEquiv.ofBijective
    ((ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R S)).restrictScalars k)
    (ramifiedOrdinaryFiberRefinement_bijective k (S := S) hqr)

/-- Compare the two original quotients through the common ramification. -/
def ramifiedOrdinaryFiberMapOfCommonDegree (hpr : p ∣ r) (hqr : q ∣ r)
    (f : P r S →ₐ[Q r] P r T) :
    (P p S ⧸ I p S) →ₐ[k] (P q T ⧸ I q T) :=
  (ramifiedOrdinaryFiberRefinementEquiv k (S := T) hqr).symm.toAlgHom.comp
    ((ramifiedMarkedOrdinaryFiberMap k f).comp
      (ramifiedOrdinaryFiberRefinementEquiv k (S := S) hpr).toAlgHom)

theorem ramifiedOrdinaryFiberMapOfCommonDegree_refined (hpr : p ∣ r) (hqr : q ∣ r)
    (f : P r S →ₐ[Q r] P r T) (x : P p S ⧸ I p S) :
    ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R T)
        (ramifiedOrdinaryFiberMapOfCommonDegree k hpr hqr f x) =
      ramifiedMarkedOrdinaryFiberMap k f
        (ramifiedOrdinaryFiberRefinement k hpr (AlgHom.id R S) x) := by
  exact (ramifiedOrdinaryFiberRefinementEquiv k (S := T) hqr).apply_symm_apply _

end FiberMaps

section EvaluatedPVCharts

variable {k B U V : Type u} [Field k] [CommRing B] [CommRing U] [CommRing V]
  [Algebra k B] [Algebra k U] [Algebra k V] [Algebra B U] [Algebra B V]
  [IsScalarTower k B U] [IsScalarTower k B V] [Nontrivial U] [Nontrivial V]
  (dB : Derivation k B B) (dU : Derivation k U U) (dV : Derivation k V V)
  (hU : ∀ b, dU (algebraMap B U b) = algebraMap B U (dB b))
  (hV : ∀ b, dV (algebraMap B V b) = algebraMap B V (dB b))

local notation "C" => pvConstantAlgebra dB dU hU
local notation "D" => pvConstantAlgebra dB dV hV

variable (mU : Function.Bijective (pvConstantMultiplication dB dU hU))
  (mV : Function.Bijective (pvConstantMultiplication dB dV hV))
  (cU : ∀ u, dU u = 0 → ∃ c : k, algebraMap k U c = u)
  (cV : ∀ v, dV v = 0 → ∃ c : k, algebraMap k V c = v)
  (flatU : Module.FaithfullyFlat B U) (flatV : Module.FaithfullyFlat B V)
  (ftU : Algebra.FiniteType k (pvConstantAlgebra dB dU hU))
  (ftV : Algebra.FiniteType k (pvConstantAlgebra dB dV hV))
  (f : U →ₐ[B] V) (hf : ∀ u, dV (f u) = f (dU u))

local notation "X" => pvConstantsTorsor dB dU hU mU cU flatU ftU
local notation "Y" => pvConstantsTorsor dB dV hV mV cV flatV ftV
local notation "j" => pvConstantBialgMap dB dU dV hU hV f hf mU mV cU cV

private theorem pvOrdinaryFiberChart_natural_eval
    (b : B →ₐ[k] k) (s : U →ₐ[k] k) (t : V →ₐ[k] k)
    (hs : s.comp (IsScalarTower.toAlgHom k B U) = b)
    (ht : t.comp (IsScalarTower.toAlgHom k B V) = b)
    (hst : t.comp (f.restrictScalars k) = s) (x : U) :
    letI := pvConstantHopfAlgebra dB dU hU mU cU
    letI := pvConstantHopfAlgebra dB dV hV mV cV
    pointTensorEval t D ((Y).coaction (f x)) = j (pointTensorEval s C ((X).coaction x)) := by
  letI := pvConstantHopfAlgebra dB dU hU mU cU
  letI := pvConstantHopfAlgebra dB dV hV mV cV
  letI : Algebra B k := b.toRingHom.toAlgebra
  have h : markedTorsorChartOfLift b Y t ht ((1 : k) ⊗ₜ[B] f x) =
      j (markedTorsorChartOfLift b X s hs ((1 : k) ⊗ₜ[B] x)) :=
    DFunLike.congr_fun
      (pvOrdinaryFiberChart_natural dB dU dV hU hV mU mV cU cV flatU flatV ftU ftV f hf b s t hs ht hst)
      ((1 : k) ⊗ₜ[B] x)
  simpa only [markedTorsorChartOfLift_includeRight] using h

end EvaluatedPVCharts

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
/-- The injective Hopf comparison at a common ramification is the transition
in the original quotient charts determined by compatible refined points. -/
theorem exists_ramifiedCommonDegreeMarkedChartTransition
    (X : WideE.AffineHopfTorsor k (Q p) (P p S) H)
    (Y : WideE.AffineHopfTorsor k (Q q) (P q T) J)
    (hX : ∀ u, tensorDerivation δSp (X.coaction u) = X.coaction (δSp u))
    (hY : ∀ v, tensorDerivation δTq (Y.coaction v) = Y.coaction (δTq v))
    (cS : ∀ u : P r S, δSr u = 0 → ∃ c : k, algebraMap k (P r S) c = u)
    (cT : ∀ v : P r T, δTr v = 0 → ∃ c : k, algebraMap k (P r T) c = v)
    (f : P r S →ₐ[Q r] P r T) (hf : ∀ u, δTr (f u) = f (δSr u)) (hi : Function.Injective f) :
    ∃ j : H →ₐc[k] J, Function.Injective j ∧
      ∀ (s : P r S →ₐ[k] k) (t : P r T →ₐ[k] k)
        (hs : s.comp (IsScalarTower.toAlgHom k (Q r) (P r S)) = b)
        (ht : t.comp (IsScalarTower.toAlgHom k (Q r) (P r T)) = b),
        t.comp (f.restrictScalars k) = s → ∀ x : P p S ⧸ I p S,
          ramifiedMarkedOrdinaryFiberChart k Y (t.comp iT) (ramifiedMarkedPoint_pullback k hqr t ht)
              (ramifiedOrdinaryFiberMapOfCommonDegree k hpr hqr f x) =
            j (ramifiedMarkedOrdinaryFiberChart k X (s.comp iS)
              (ramifiedMarkedPoint_pullback k hpr s hs) x) := by
  obtain ⟨mS, jS, hjS⟩ := exists_ramifiedRelativeRefinementHopfEquiv k hpr hp hr dS hdS X hX cS
  obtain ⟨mT, jT, hjT⟩ := exists_ramifiedRelativeRefinementHopfEquiv k hqr hq hr dT hdT Y hY cT
  letI := pvConstantHopfAlgebra δQr δSr hSr mS cS
  letI := pvConstantHopfAlgebra δQr δTr hTr mT cT
  let Xr := ramifiedRefinedPVTorsor k hpr hr dS hdS X mS cS jS.toAlgEquiv
  let Yr := ramifiedRefinedPVTorsor k hqr hr dT hdT Y mT cT jT.toAlgEquiv
  letI := Xr.faithfullyFlat
  letI := Yr.faithfullyFlat
  let g := pvConstantBialgMap δQr δSr δTr hSr hTr f hf mS mT cS cT
  have hg := pvConstantBialgMap_injective δQr δSr δTr hSr hTr f hf mS mT cS cT hi
  let j := jT.symm.toBialgHom.comp (g.comp jS.toBialgHom)
  refine ⟨j, jT.symm.injective.comp (hg.comp jS.injective), ?_⟩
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
  change χT y = j (χS x)
  apply jT.injective
  calc
    jT (χT y) = χTr (ramifiedOrdinaryFiberRefinement k hqr (AlgHom.id R T) y) := hTarget.symm
    _ = χTr (ramifiedMarkedOrdinaryFiberMap k f xr) :=
      congrArg χTr (ramifiedOrdinaryFiberMapOfCommonDegree_refined k hpr hqr f x)
    _ = g (χSr xr) := hMiddle xr
    _ = g (jS (χS x)) := congrArg g hSource
    _ = jT (j (χS x)) := (jT.apply_symm_apply _).symm

end CommonDegree

end

end EValuesFactorization
