import EValuesFactorization.PVRefinedMarkedFiber

/-! Comparing a refined torsor coaction on the original stage. -/

noncomputable section

namespace EValuesFactorization

open StrictEUnit WideE
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower ramifiedRelativeGroundRightTower

section Native

universe u

variable (k : Type u) [Field k] [CharZero k] {q r : ℕ} {S H : Type u}
  [CommRing S] [Algebra (LaurentPolynomial k) S] [Algebra k S]
  [IsScalarTower k (LaurentPolynomial k) S] [CommRing H] [HopfAlgebra k H]
  [Nontrivial (RamifiedRelativeStage k r S)]
  (hqr : q ∣ r) (hr : 0 < r) (dS : Derivation k S S)
  (hd : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))

local notation "R" => LaurentPolynomial k
local notation "P" => RamifiedRelativeStage k
local notation "Q" => RamifiedLogBase k
local notation "δQr" => ramifiedLogEulerDerivation k r
local notation "δPr" => ramifiedRelativeStageEulerDerivation k hr dS hd
local notation "hPr" => ramifiedRelativeStageEulerDerivation_right k hr dS hd
local notation "K" => pvConstantAlgebra δQr δPr hPr
local notation "E" => ramifiedRelativeBaseChangeEquiv k hqr (S := S)
local notation "i" => AlgHom.restrictScalars k (ramifiedRelativeStageRefinement k hqr (AlgHom.id R S))

variable (X : AffineHopfTorsor k (RamifiedLogBase k q) (RamifiedRelativeStage k q S) H)
  (mR : Function.Bijective (pvConstantMultiplication (ramifiedLogEulerDerivation k r)
    (ramifiedRelativeStageEulerDerivation k hr dS hd)
    (ramifiedRelativeStageEulerDerivation_right k hr dS hd)))
  (cR : ∀ x : RamifiedRelativeStage k r S, ramifiedRelativeStageEulerDerivation k hr dS hd x = 0 →
    ∃ c : k, algebraMap k (RamifiedRelativeStage k r S) c = x)

local notation "hopf" => pvConstantHopfAlgebra (ramifiedLogEulerDerivation k r)
  (ramifiedRelativeStageEulerDerivation k hr dS hd)
  (ramifiedRelativeStageEulerDerivation_right k hr dS hd) mR cR

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 85000 in
/-- The given chart-one comparison over the refined stage intertwines
its coaction with the coaction on all original stage elements. -/
theorem ramifiedRefinedPVTorsor_coaction_native
    (j : H ≃ₐ[k] K)
    (hj : letI := ramifiedRefinementAlgebra k hqr
      ∀ a : H, (j a : P r S ⊗[Q r] P r S) =
        Algebra.TensorProduct.congr E E
          ((algebraTensorBaseChangeEquiv (k := Q q) (Q r) (P q S) (P q S)).symm
            ((1 : Q r) ⊗ₜ[Q q] X.chart ((1 : P q S) ⊗ₜ[k] a)))) :
    letI := hopf
    ∀ x : P q S,
      (ramifiedRefinedPVTorsor k hqr hr dS hd X mR cR j).coaction (i x) =
        Algebra.TensorProduct.map i j.toAlgHom (X.coaction x) := by
  letI := hopf
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  let Y := ramifiedRefinedPVTorsor k hqr hr dS hd X mR cR j
  let f := i
  let j' := j.toAlgHom
  have hcoord (a : H) : (j' a : P r S ⊗[Q r] P r S) =
      Algebra.TensorProduct.congr E E
        ((X.baseChange (A := Q r)).chart ((1 : Q r ⊗[Q q] P q S) ⊗ₜ[k] a)) := by
    rw [affineTorsorBaseChange_chart_includeRight]
    exact hj a
  exact affineCoaction_transport_baseChange X E Y.coaction j' f
    (ramifiedRelativeBaseChangeEquiv_includeRight k hqr)
    (pvCoaction_transport_of_coordinates (X.baseChange (A := Q r)) E δQr δPr hPr mR j' hcoord)

end Native

end EValuesFactorization
