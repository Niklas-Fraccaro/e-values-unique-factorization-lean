import EValuesFactorization.NumericalCharacterReductivePolynomialTower
import EValuesFactorization.WidePVCharacterKernelHopfTower

/-! The compatible reductive and polynomial factors of the actual
numerical character kernels. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

section ActualTower

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance characterReductiveStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) :=
  widePVGroupHopf (P n)
local instance characterReductiveStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

set_option maxHeartbeats 2600000 in
/-- The actual numerical tower with its compatible reductive quotient
charts and polynomial unipotent factor. -/
def HasWidePVCharacterReductivePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ) (n₀ : ℕ) : Prop :=
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  ∃ (p : ∀ n, Dₙ n →ₐ[k₀] k₀) (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ)
    (hev : ∀ n, Injective (ev n))
    (classify : ∀ n (u : (Hₙ n)ˣ), IsAlgebraicScalarExp (ev n (u : Hₙ n))),
    (∀ n, ev n = widePVActualNumericalEmbedding (P n) (p n)) ∧
    (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n) ∧
    HasNumericalCharacterReductivePolynomialTower A ev hev classify n₀

set_option maxHeartbeats 3700000 in
theorem HasWidePVCharacterKernelHopfTower.reductivePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ) (n₀ : ℕ)
    (h : HasWidePVCharacterKernelHopfTower F P A hB hV) :
    HasWidePVCharacterReductivePolynomialTower F P A hB hV n₀ := by
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  obtain ⟨p, ev, hev, classify, _, he, hp, _, _, _, _, hTower⟩ := h
  exact ⟨p, ev, hev, classify, he, hp,
    HasNumericalCharacterKernelHopfTower.reductivePolynomialTower A ev hev classify n₀ hTower⟩

set_option maxHeartbeats 3300000 in
/-- The numerical tower of either value ring supplies the reductive and
polynomial factors, with its original marked comparisons. -/
theorem exists_widePVCharacterReductivePolynomialTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n)
    (n₀ : ℕ) :
    HasWidePVCharacterReductivePolynomialTower F P A hB hV n₀ :=
  HasWidePVCharacterKernelHopfTower.reductivePolynomialTower F P A hB hV n₀
    (exists_widePVCharacterKernelHopfTower F P A hB hV hD cover phase)

end ActualTower

end

end EValuesFactorization
