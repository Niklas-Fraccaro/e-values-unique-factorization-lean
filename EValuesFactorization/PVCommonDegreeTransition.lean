import EValuesFactorization.WideRamificationBaseChange
import EValuesFactorization.PVEquivTransport

/-! Comparing PV group coordinates over a common ramification degree. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE
open scoped TensorProduct

section Transport

variable {k B U V H : Type*} [Field k] [CommRing B] [CommRing U] [CommRing V] [CommRing H]
  [Algebra k B] [Algebra k U] [Algebra k V] [Algebra B U] [Algebra B V]
  [IsScalarTower k B U] [IsScalarTower k B V] [Nontrivial U] [Nontrivial V] [HopfAlgebra k H]
  (dB : Derivation k B B) (dU : Derivation k U U) (dV : Derivation k V V)
  (hU : ∀ a, dU (algebraMap B U a) = algebraMap B U (dB a))
  (hV : ∀ a, dV (algebraMap B V a) = algebraMap B V (dB a))
  (cU : ∀ u, dU u = 0 → ∃ c : k, algebraMap k U c = u)
  (cV : ∀ v, dV v = 0 → ∃ c : k, algebraMap k V c = v)
  (e : U ≃ₐ[B] V) (he : ∀ u, dV (e u) = e (dU u))

include he in
private theorem exists_pvCoordinateEquiv_transport (coordinate : H → U ⊗[B] U)
    (h : ∃ mU : Function.Bijective (pvConstantMultiplication dB dU hU),
      letI := pvConstantHopfAlgebra dB dU hU mU cU
      ∃ j : H ≃ₐc[k] pvConstantAlgebra dB dU hU, ∀ a : H, (j a : U ⊗[B] U) = coordinate a) :
    ∃ mV : Function.Bijective (pvConstantMultiplication dB dV hV),
      letI := pvConstantHopfAlgebra dB dV hV mV cV
      ∃ j : H ≃ₐc[k] pvConstantAlgebra dB dV hV, ∀ a : H,
        (j a : V ⊗[B] V) = Algebra.TensorProduct.congr e e (coordinate a) := by
  obtain ⟨mU, j, hj⟩ := h
  have hs (v : V) : dU (e.symm v) = e.symm (dV v) := by
    apply e.injective
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  have mV := pvConstantMultiplication_bijective_of_algEquiv dB dV dU hV hU e.symm hs mU
  letI := pvConstantHopfAlgebra dB dU hU mU cU
  letI := pvConstantHopfAlgebra dB dV hV mV cV
  let j' := pvConstantBialgEquivOfAlgEquiv dB dU dV hU hV e he mU mV cU cV
  refine ⟨mV, j.trans j', fun a => ?_⟩
  change (pvConstantAlgEquiv dB dU dV hU hV e he (j a) : V ⊗[B] V) = _
  rw [pvConstantAlgEquiv_coe, hj]

private theorem exists_injectivePVGroupComparison
    {J : Type*} [CommRing J] [HopfAlgebra k J]
    [Module.FaithfullyFlat B U] [Module.FaithfullyFlat B V]
    (mU : Function.Bijective (pvConstantMultiplication dB dU hU))
    (mV : Function.Bijective (pvConstantMultiplication dB dV hV))
    (jU : letI := pvConstantHopfAlgebra dB dU hU mU cU
      H ≃ₐc[k] pvConstantAlgebra dB dU hU)
    (jV : letI := pvConstantHopfAlgebra dB dV hV mV cV
      J ≃ₐc[k] pvConstantAlgebra dB dV hV)
    (f : U →ₐ[B] V) (hf : ∀ u, dV (f u) = f (dU u)) (hi : Function.Injective f) :
    ∃ j : H →ₐc[k] J, Function.Injective j := by
  letI := pvConstantHopfAlgebra dB dU hU mU cU
  letI := pvConstantHopfAlgebra dB dV hV mV cV
  let g := pvConstantBialgMap dB dU dV hU hV f hf mU mV cU cV
  have hg := pvConstantBialgMap_injective dB dU dV hU hV f hf mU mV cU cV hi
  exact ⟨jV.symm.toBialgHom.comp (g.comp jU.toBialgHom),
    jV.symm.injective.comp (hg.comp jU.injective)⟩

end Transport

section Ramified

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

variable (k : Type*) [Field k] {q r : ℕ}
  {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]
  [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]
  {H : Type*} [CommRing H] [HopfAlgebra k H]

local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

/-- The actual refined relative stage is faithfully flat over its ramified base. -/
theorem ramifiedRelativeStage_refinement_faithfullyFlat
    (hqr : q ∣ r) (X : WideE.AffineHopfTorsor k (Q q) (P q S) H) :
    Module.FaithfullyFlat (Q r) (P r S) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  letI := (X.baseChange (A := Q r)).faithfullyFlat
  exact Module.FaithfullyFlat.of_linearEquiv (Q r) (Q r ⊗[Q q] P q S)
    (ramifiedRelativeBaseChangeEquiv k hqr (S := S)).symm.toLinearEquiv

variable [CharZero k] [Nontrivial (RamifiedRelativeStage k r S)]
  (hqr : q ∣ r) (hq : 0 < q) (hr : 0 < r) (dS : Derivation k S S)
  (hd : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))

local notation "δQq" => ramifiedLogEulerDerivation k q
local notation "δQr" => ramifiedLogEulerDerivation k r
local notation "δPq" => ramifiedRelativeStageEulerDerivation k hq dS hd
local notation "δPr" => ramifiedRelativeStageEulerDerivation k hr dS hd
local notation "hPq" => ramifiedRelativeStageEulerDerivation_right k hq dS hd
local notation "hPr" => ramifiedRelativeStageEulerDerivation_right k hr dS hd
local notation "hQr" => ramifiedRefinementEulerDerivation k hqr hq hr
local notation "E" => ramifiedRelativeBaseChangeEquiv k hqr (S := S)

set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The Hopf coordinates of a differential torsor at degree (q) are the
canonical PV coordinates of its actual stage at degree (r). -/
theorem exists_ramifiedRelativeRefinementHopfEquiv
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H)
    (hX : ∀ x, tensorDerivation δPq (X.coaction x) = X.coaction (δPq x))
    (hc : ∀ x : P r S, δPr x = 0 → ∃ c : k, algebraMap k (P r S) c = x) :
    letI := ramifiedRefinementAlgebra k hqr
    ∃ m : Function.Bijective (pvConstantMultiplication δQr δPr hPr),
      letI := pvConstantHopfAlgebra δQr δPr hPr m hc
      ∃ j : H ≃ₐc[k] pvConstantAlgebra δQr δPr hPr, ∀ a : H,
        (j a : P r S ⊗[Q r] P r S) =
          Algebra.TensorProduct.congr E E
            ((algebraTensorBaseChangeEquiv (k := Q q) (Q r) (P q S) (P q S)).symm
              ((1 : Q r) ⊗ₜ[Q q] X.chart ((1 : P q S) ⊗ₜ[k] a))) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  letI : Nontrivial (Q r ⊗[Q q] P q S) := (E).symm.injective.nontrivial
  let D := ramifiedRelativeBaseChangeEulerDerivation k hqr hq hr dS hd
  let hD := pvBaseChangeDerivation_algebraMap δQq δPq hPq δQr hQr
  exact exists_pvCoordinateEquiv_transport δQr D δPr hD hPr
    (ramifiedRelativeBaseChange_constants k hqr hq hr dS hd hc) hc E
    (ramifiedRelativeBaseChangeEquiv_differential k hqr hq hr dS hd) _
    (exists_ramifiedRelativeBaseChangeHopfEquiv k hqr hq hr dS hd X hX hc)

end Ramified

section CommonDegree

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

variable (k : Type*) [Field k] [CharZero k] {p q r : ℕ}
  {S T : Type*} [CommRing S] [CommRing T]
  [Algebra (LaurentPolynomial k) S] [Algebra (LaurentPolynomial k) T]
  [Algebra k S] [Algebra k T]
  [IsScalarTower k (LaurentPolynomial k) S] [IsScalarTower k (LaurentPolynomial k) T]
  {H J : Type*} [CommRing H] [CommRing J] [HopfAlgebra k H] [HopfAlgebra k J]
  [Nontrivial (RamifiedRelativeStage k r S)] [Nontrivial (RamifiedRelativeStage k r T)]

local notation "Q" => RamifiedLogBase k
local notation "P" => RamifiedRelativeStage k

variable (hpr : p ∣ r) (hqr : q ∣ r) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
  (dS : Derivation k S S) (dT : Derivation k T T)
  (hdS : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))
  (hdT : ∀ a, dT (algebraMap (LaurentPolynomial k) T a) =
    algebraMap (LaurentPolynomial k) T (WideE.laurentEulerDerivation a))

local notation "δSp" => ramifiedRelativeStageEulerDerivation k hp dS hdS
local notation "δTq" => ramifiedRelativeStageEulerDerivation k hq dT hdT
local notation "δSr" => ramifiedRelativeStageEulerDerivation k hr dS hdS
local notation "δTr" => ramifiedRelativeStageEulerDerivation k hr dT hdT

include hpr hqr in
set_option maxHeartbeats 1250000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- A differential injection over a common ramification degree induces
an injective homomorphism of the original PV coordinate Hopf algebras. -/
theorem exists_ramifiedCommonDegreeTransition
    (X : WideE.AffineHopfTorsor k (Q p) (P p S) H)
    (Y : WideE.AffineHopfTorsor k (Q q) (P q T) J)
    (hX : ∀ u, tensorDerivation δSp (X.coaction u) = X.coaction (δSp u))
    (hY : ∀ v, tensorDerivation δTq (Y.coaction v) = Y.coaction (δTq v))
    (cS : ∀ u : P r S, δSr u = 0 → ∃ c : k, algebraMap k (P r S) c = u)
    (cT : ∀ v : P r T, δTr v = 0 → ∃ c : k, algebraMap k (P r T) c = v)
    (f : P r S →ₐ[Q r] P r T) (hf : ∀ u, δTr (f u) = f (δSr u)) (hi : Function.Injective f) :
    ∃ j : H →ₐc[k] J, Function.Injective j := by
  obtain ⟨mS, jS, _⟩ := exists_ramifiedRelativeRefinementHopfEquiv k hpr hp hr dS hdS X hX cS
  obtain ⟨mT, jT, _⟩ := exists_ramifiedRelativeRefinementHopfEquiv k hqr hq hr dT hdT Y hY cT
  letI := ramifiedRelativeStage_refinement_faithfullyFlat k hpr X
  letI := ramifiedRelativeStage_refinement_faithfullyFlat k hqr Y
  exact exists_injectivePVGroupComparison (ramifiedLogEulerDerivation k r) δSr δTr
    (ramifiedRelativeStageEulerDerivation_right k hr dS hdS)
    (ramifiedRelativeStageEulerDerivation_right k hr dT hdT) cS cT mS mT jS jT f hf hi

end CommonDegree

end

end EValuesFactorization
