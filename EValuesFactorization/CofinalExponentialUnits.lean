import EValuesFactorization.FirstOrderExponentialValues
import EValuesFactorization.WideCommonRamification

/-! Actual exponential units in cofinal Laurent stages and their Euler equations after
ramification. -/

noncomputable section

open WideE LaurentPolynomial
open scoped WideE TensorProduct

namespace EValuesFactorization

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

/-- A nested cover contains both exponential phases in a common stage, where they are
mutually inverse. -/
theorem exists_wideLaurentExponentialUnit_in_cofinalStages
    (S : ℕ → Subalgebra R₀ WidePunctured) (hmono : Monotone S)
    (hcover : ∀ f : WidePunctured, ∃ n, f ∈ S n) (b : k₀) :
    ∃ (n : ℕ) (u : (S n)ˣ), ((u : S n) : WidePunctured) = wideLaurentExponential b ∧
      puncturedEvaluation 1 ((u : S n) : WidePunctured) = Complex.exp (b : ℂ) := by
  obtain ⟨p, hp⟩ := hcover (wideLaurentExponential b)
  obtain ⟨m, hm⟩ := hcover (wideLaurentExponential (-b))
  let n := max p m
  have hpos : wideLaurentExponential b ∈ S n := hmono (le_max_left p m) hp
  have hneg : wideLaurentExponential (-b) ∈ S n := hmono (le_max_right p m) hm
  exact ⟨n, wideLaurentExponentialUnit (S n) b hpos hneg,
    wideLaurentExponentialUnit_coe (S n) b hpos hneg,
    wideLaurentExponentialUnit_evaluate (S n) b hpos hneg⟩


local instance (priority := 4500) cofinalExponentialTensorMul
    (S : Subalgebra R₀ WidePunctured) (q : ℕ) : Mul (P₀ q S) :=
  (wideCommonTensorRing S q).toMul

variable (S : Subalgebra R₀ WidePunctured) (q : ℕ) (hq : 0 < q)
  (hS : ∀ x ∈ S, widePuncturedDerivation x ∈ S)


/-- The exponential unit keeps its first-order equation in the actual relative stage.
The coefficient is the image of `C b * T 1` in the ramified base. -/
theorem wideCommonRamificationDerivation_exponentialUnit
    (b : k₀) (u : Sˣ) (hu : ((u : S) : WidePunctured) = wideLaurentExponential b) :
    let left : S →ₐ[R₀] P₀ q S := Algebra.TensorProduct.includeLeft
    let right : (Q₀ q) →ₐ[R₀] P₀ q S := Algebra.TensorProduct.includeRight
    let coefficient : Q₀ q := algebraMap R₀ (Q₀ q) (C b * T 1)
    wideCommonRamificationDerivation S q hq hS (left (u : S)) =
      right coefficient * left (u : S) := by
  intro left right coefficient
  let c : R₀ := C b * T 1
  have hEuler : wideStageEulerDerivation S hS (u : S) = algebraMap R₀ S c * (u : S) := by
    apply Subtype.ext
    change wideEulerDerivation ((u : S) : WidePunctured) =
      puncturedLaurentEmbedding c * ((u : S) : WidePunctured)
    rw [hu]
    exact wideLaurentExponential_euler b
  have hcoeff : left (algebraMap R₀ S c) =
      right (algebraMap R₀ (Q₀ q) c) :=
    DFunLike.congr_fun
      (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R₀)
        (A := ↥S) (B := Q₀ q)) c
  calc
    _ = left (wideStageEulerDerivation S hS (u : S)) := by
      change wideCommonRamificationDerivation S q hq hS ((u : S) ⊗ₜ[R₀] (1 : Q₀ q)) =
        wideStageEulerDerivation S hS (u : S) ⊗ₜ[R₀] (1 : Q₀ q)
      rw [wideCommonRamificationDerivation, ramifiedRelativeStageEulerDerivation_tmul,
        Derivation.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
    _ = _ := by rw [hEuler, map_mul, hcoeff]

end EValuesFactorization
