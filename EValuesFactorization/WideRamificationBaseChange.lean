import EValuesFactorization.WideCommonRamification
import EValuesFactorization.RelativeTensorBaseChange
import EValuesFactorization.PVConstantBaseChange

/-! A common ramification converts the actual Laurent stages by differential
scalar extension. -/

namespace EValuesFactorization

noncomputable section

open StrictEUnit WideE LaurentPolynomial
open scoped TensorProduct WideE

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

section Generic

variable (k : Type*) [Field k] {q r : ℕ} (hqr : q ∣ r)

local notation "R" => LaurentPolynomial k
local notation "Q" => RamifiedLogBase k

/-- The scalar extension realizing (u_q = u_r^{r/q}) and fixing the logarithm. -/
abbrev ramifiedRefinementAlgebra : Algebra (Q q) (Q r) :=
  (ramifiedLogBaseRefinement k hqr).toRingHom.toAlgebra

theorem ramifiedRefinementLaurentTower :
    letI := ramifiedRefinementAlgebra k hqr
    IsScalarTower R (Q q) (Q r) := by
  letI := ramifiedRefinementAlgebra k hqr
  exact IsScalarTower.of_algebraMap_eq fun a => ((ramifiedLogBaseRefinement k hqr).commutes a).symm

theorem ramifiedRefinementGroundTower :
    letI := ramifiedRefinementAlgebra k hqr
    IsScalarTower k (Q q) (Q r) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementLaurentTower k hqr
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply k R (Q q), ← IsScalarTower.algebraMap_apply R (Q q) (Q r)]
  exact IsScalarTower.algebraMap_apply k R (Q r) c

variable {S : Type*} [CommRing S] [Algebra (LaurentPolynomial k) S]

local notation "P" => RamifiedRelativeStage k

/-- Extending the right base replaces the ramification degree of the Laurent stage. -/
def ramifiedRelativeBaseChangeEquiv :
    letI := ramifiedRefinementAlgebra k hqr
    Q r ⊗[Q q] P q S ≃ₐ[Q r] P r S := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementLaurentTower k hqr
  exact relativeTensorBaseChangeEquiv

@[simp] theorem ramifiedRelativeBaseChangeEquiv_tmul (a : Q r) (s : S) (b : Q q) :
    letI := ramifiedRefinementAlgebra k hqr
    ramifiedRelativeBaseChangeEquiv k hqr (a ⊗ₜ[Q q] (s ⊗ₜ[R] b)) =
      s ⊗ₜ[R] (ramifiedLogBaseRefinement k hqr b * a) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementLaurentTower k hqr
  exact relativeTensorBaseChangeEquiv_tmul a s b

/-- A map of prefactors at a common degree fixes the ramified base. -/
def ramifiedRelativeSameBaseMap {T : Type*} [CommRing T] [Algebra R T] (f : S →ₐ[R] T) :
    P q S →ₐ[Q q] P q T :=
  { (Algebra.TensorProduct.map f (AlgHom.id R (Q q))).toRingHom with
    commutes' := fun b => by
      change Algebra.TensorProduct.map f (AlgHom.id R (Q q)) ((1 : S) ⊗ₜ[R] b) =
        (1 : T) ⊗ₜ[R] b
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg (fun t : T => t ⊗ₜ[R] b) (map_one f) }

section Differential

variable [CharZero k] [Algebra k S] [IsScalarTower k (LaurentPolynomial k) S]

local instance ramifiedRelativeGroundRightTower (n : ℕ) : IsScalarTower k (Q n) (P n S) :=
  relativeTensorRightScalarTower («R» := R) (B := Q n) (S := S) (k := k)

variable (hq : 0 < q) (hr : 0 < r) (dS : Derivation k S S)
  (hd : ∀ a, dS (algebraMap (LaurentPolynomial k) S a) =
    algebraMap (LaurentPolynomial k) S (WideE.laurentEulerDerivation a))

/-- Euler differentiation on a relative stage extends that of its ramified base. -/
theorem ramifiedRelativeStageEulerDerivation_right (b : Q q) :
    ramifiedRelativeStageEulerDerivation k hq dS hd (algebraMap (Q q) (P q S) b) =
      algebraMap (Q q) (P q S) (ramifiedLogEulerDerivation k q b) :=
  mixedRelativeTensorDerivation_right_algebraMap WideE.laurentEulerDerivation
    (ramifiedLogEulerDerivation k q) dS (ramifiedLogEulerDerivation_algebraMap k hq) hd b

/-- The Euler derivation is preserved by the ramified substitution of the base. -/
theorem ramifiedRefinementEulerDerivation (hq : 0 < q) (hr : 0 < r) (b : Q q) :
    letI := ramifiedRefinementAlgebra k hqr
    ramifiedLogEulerDerivation k r (algebraMap (Q q) (Q r) b) =
      algebraMap (Q q) (Q r) (ramifiedLogEulerDerivation k q b) :=
  ramifiedLogBaseRefinement_differential k hqr hq hr b

local notation "δQq" => ramifiedLogEulerDerivation k q
local notation "δQr" => ramifiedLogEulerDerivation k r
local notation "δPq" => ramifiedRelativeStageEulerDerivation k hq dS hd
local notation "δPr" => ramifiedRelativeStageEulerDerivation k hr dS hd
local notation "hP" => ramifiedRelativeStageEulerDerivation_right k hq dS hd
local notation "hQ" => ramifiedRefinementEulerDerivation k hqr hq hr
local notation "D" => pvBaseChangeDerivation δQq δPq hP δQr hQ
local notation "E" => ramifiedRelativeBaseChangeEquiv k hqr (S := S)

/-- Euler differentiation on the stage after scalar extension. -/
def ramifiedRelativeBaseChangeEulerDerivation :=
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  D

/-- The stage replacement also intertwines the relative Euler derivations. -/
theorem ramifiedRelativeBaseChangeEquiv_differential :
    letI := ramifiedRefinementAlgebra k hqr
    letI := ramifiedRefinementGroundTower k hqr
    ∀ x : Q r ⊗[Q q] P q S, δPr (E x) = E (D x) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementLaurentTower k hqr
  letI := ramifiedRefinementGroundTower k hqr
  exact relativeTensorBaseChangeEquiv_differential WideE.laurentEulerDerivation
    δQq δQr dS (ramifiedLogEulerDerivation_algebraMap k hq)
    (ramifiedLogEulerDerivation_algebraMap k hr) hd hQ

/-- Exact ground constants at the refined stage give exact constants after base change. -/
theorem ramifiedRelativeBaseChange_constants
    (hconst : ∀ x : P r S, δPr x = 0 → ∃ c : k, algebraMap k (P r S) c = x) :
    letI := ramifiedRefinementAlgebra k hqr
    letI := ramifiedRefinementGroundTower k hqr
    ∀ x : Q r ⊗[Q q] P q S, D x = 0 → ∃ c : k, algebraMap k (Q r ⊗[Q q] P q S) c = x := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  intro x hx
  have hz : δPr (E x) = 0 :=
    (ramifiedRelativeBaseChangeEquiv_differential k hqr hq hr dS hd x).trans
      ((congrArg (fun y => E y) hx).trans (E).map_zero)
  obtain ⟨c, hc⟩ := hconst (E x) hz
  exact ⟨c, (E).injective ((((E).restrictScalars k).commutes c).trans hc)⟩

variable {H : Type*} [CommRing H] [HopfAlgebra k H] [Nontrivial (RamifiedRelativeStage k r S)]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 65000 in
/-- Passing to a common ramification preserves the Hopf algebra of a
differential torsor when the refined stage has the same constants. -/
theorem exists_ramifiedRelativeBaseChangeHopfEquiv
    (X : WideE.AffineHopfTorsor k (Q q) (P q S) H)
    (hX : ∀ x, tensorDerivation δPq (X.coaction x) = X.coaction (δPq x))
    (hc : ∀ x : P r S, δPr x = 0 → ∃ c : k, algebraMap k (P r S) c = x) :
    letI := ramifiedRefinementAlgebra k hqr
    letI := ramifiedRefinementGroundTower k hqr
    letI : Nontrivial (Q r ⊗[Q q] P q S) := (E).symm.injective.nontrivial
    let δ := D
    let hD := pvBaseChangeDerivation_algebraMap δQq δPq hP δQr hQ
    ∃ hM : Function.Bijective (pvConstantMultiplication δQr δ hD),
      letI := pvConstantHopfAlgebra δQr δ hD hM
        (ramifiedRelativeBaseChange_constants k hqr hq hr dS hd hc)
      ∃ e : H ≃ₐc[k] pvConstantAlgebra δQr δ hD, ∀ h : H,
        (e h : (Q r ⊗[Q q] P q S) ⊗[Q r] (Q r ⊗[Q q] P q S)) =
          (algebraTensorBaseChangeEquiv (k := Q q) (Q r) (P q S) (P q S)).symm
            ((1 : Q r) ⊗ₜ[Q q] X.chart ((1 : P q S) ⊗ₜ[k] h)) := by
  letI := ramifiedRefinementAlgebra k hqr
  letI := ramifiedRefinementGroundTower k hqr
  letI : Nontrivial (Q r ⊗[Q q] P q S) := (E).symm.injective.nontrivial
  exact exists_pvConstantHopfEquiv_baseChange X δQq δPq δQr hP hQ hX
    (ramifiedRelativeBaseChange_constants k hqr hq hr dS hd hc)

end Differential

end Generic

section Actual

local notation "k₀" => WideE.AlgebraicComplex
local notation "R₀" => LaurentPolynomial k₀
local notation "Q₀" => RamifiedLogBase k₀
local notation "P₀" => RamifiedRelativeStage k₀

set_option synthInstance.maxHeartbeats 55000
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

attribute [local instance 3000] wideCommonPrefactorRing wideCommonPrefactorSemiring
  wideCommonPrefactorAddGroup wideCommonPrefactorAddMonoid wideCommonPrefactorAddZero
  wideCommonPrefactorSelfModule wideCommonPrefactorAlgebra wideCommonPrefactorModule
  wideCommonPrefactorScalars wideCommonPrefactorScalarModule wideCommonPrefactorScalarCommutes
attribute [local instance 3200] wideCommonPrefactorScalarAction
  wideCommonPrefactorLaurentAction wideCommonPrefactorTower
attribute [local instance 3500] wideCommonTensorRing
  wideCommonTensorScalars wideCommonTensorLaurentAlgebra
attribute [local instance 4000] wideCommonTensorNonAssocSemiring wideCommonTensorSemiring
  wideCommonTensorAddCommGroup wideCommonTensorRingStructure

local instance (priority := 3600) wideBaseChangeRightAlgebra
    (S : Subalgebra R₀ WidePunctured) (n : ℕ) : Algebra (Q₀ n) (P₀ n S) :=
  Algebra.TensorProduct.rightAlgebra (R := R₀) (A := ↥S) (B := Q₀ n)

local instance (priority := 3600) wideBaseChangeRightModule
    (S : Subalgebra R₀ WidePunctured) (n : ℕ) : Module (Q₀ n) (P₀ n S) :=
  (wideBaseChangeRightAlgebra S n).toModule

local instance (priority := 3600) wideBaseChangeRightAction
    (S : Subalgebra R₀ WidePunctured) (n : ℕ) : SMul (Q₀ n) (P₀ n S) :=
  (wideBaseChangeRightAlgebra S n).toSMul

variable (S : Subalgebra (LaurentPolynomial WideE.AlgebraicComplex) WidePunctured)
  {q r : ℕ} (hqr : q ∣ r) (hq : 0 < q) (hr : 0 < r)
  (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)

/-- The actual Euler derivation on a scalar extension to a common ramification. -/
def wideRamificationBaseChangeDerivation :=
  ramifiedRelativeBaseChangeEulerDerivation k₀ (S := ↥S) hqr hq hr
    (wideStageEulerDerivation S hS) (wideStageEulerDerivation_algebraMap S hS)

/-- Scalar extension to a common ramification preserves the exact constants
of an actual stage. -/
theorem wideRamificationBaseChange_constants :
    letI := ramifiedRefinementAlgebra k₀ hqr
    letI := ramifiedRefinementGroundTower k₀ hqr
    ∀ x : Q₀ r ⊗[Q₀ q] P₀ q S, wideRamificationBaseChangeDerivation S hqr hq hr hS x = 0 →
      ∃ c : k₀, algebraMap k₀ (Q₀ r ⊗[Q₀ q] P₀ q S) c = x := by
  letI := ramifiedRefinementAlgebra k₀ hqr
  letI := ramifiedRefinementGroundTower k₀ hqr
  exact ramifiedRelativeBaseChange_constants k₀ (S := ↥S) hqr hq hr
    (wideStageEulerDerivation S hS) (wideStageEulerDerivation_algebraMap S hS)
    (wideCommonRamification_constants S r hr hS)

end Actual

end

end EValuesFactorization
