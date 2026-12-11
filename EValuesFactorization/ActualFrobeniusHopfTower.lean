import EValuesFactorization.ArithmeticInfinityTower
import EValuesFactorization.LogIntegralValues
import EValuesFactorization.WidePVCoherentTower
import WideE.AffineGroupQuotient

/-! The marked finite Hopf models of the original cofinal Frobenius stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE

local notation "k" => WideE.AlgebraicComplex

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

local instance frobeniusGroundClosed : IsAlgClosed k := stage17_algebraicTaylorField_isAlgClosed

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The marked numerical charts use connected finite-type Hopf stages,
faithfully flat transitions, and the original distinguished blocks. -/
def HasActualFrobeniusHopfTower (A : Subalgebra k ℂ) : Prop :=
  ∃ (d : ℕ → ℕ) (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
    (P : ∀ n, RamifiedFundamental (F n) 0)
    (hV : Monotone fun n => wideFrobeniusAlgebra (F n)),
    let V := fun n => wideFrobeniusAlgebra (F n)
    let D := fun n => wideStageValues (V n)
    let H := fun n => widePVGroup (P n)
    letI : ∀ n, HopfAlgebra k (H n) := fun n => widePVGroupHopf (P n)
    (∀ n, D n ≤ A) ∧ (∀ a : A, ∃ n, (a : ℂ) ∈ D n) ∧
    (∃ n, restrictWide logIntegral_isWideEFunction ∈ V n) ∧
    (∀ b : k, ∃ n, wideLaurentExponential b ∈ V n ∧ wideLaurentExponential (-b) ∈ V n) ∧
    (∀ n, IsDomain (H n) ∧ Algebra.FiniteType k (H n)) ∧
    ∃ (p : ∀ n, D n →ₐ[k] k) (t : ∀ n, H n →ₐc[k] H (n + 1)),
      (∀ n, letI : Algebra (H n) (H (n + 1)) := (t n : H n →ₐ[k] H (n + 1)).toRingHom.toAlgebra
        Module.FaithfullyFlat (H n) (H (n + 1))) ∧
      (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n) ∧
      ∀ (n : ℕ) (x : D n), widePVActualNumericalChart (P (n + 1)) (p (n + 1))
          (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ)) x) =
        t n (widePVActualNumericalChart (P n) (p n) x)

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxRecDepth 4096 in
include P in
private theorem actualFrobeniusHopfTower_of_cofinal
    (A : Subalgebra k ℂ) (hV : Monotone Vₙ) (hD : ∀ n, Dₙ n ≤ A)
    (hAll : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (hLog : ∃ n, restrictWide logIntegral_isWideEFunction ∈ Vₙ n)
    (hPhase : ∀ b : k, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    HasActualFrobeniusHopfTower A := by
  letI : ∀ n, HopfAlgebra k (Hₙ n) := fun n => widePVGroupHopf (P n)
  let p₀ : Dₙ 0 →ₐ[k] k :=
    (Bialgebra.counitAlgHom k (Hₙ 0)).comp (widePVValueAlgEquiv (P 0)).toAlgHom
  obtain ⟨t, p, _, hp, ht, hChart⟩ := exists_coherentWidePVNumericalCharts F P hV p₀
  refine ⟨d, F, P, hV, hD, hAll, hLog, hPhase,
    fun n => ⟨widePVGroup_isDomain (P n), widePVGroup_finiteType (P n)⟩, p, t, ?_, hp, hChart⟩
  intro n
  letI : IsDomain (Hₙ (n + 1)) := widePVGroup_isDomain (P (n + 1))
  letI : Algebra.FiniteType k (Hₙ n) := widePVGroup_finiteType (P n)
  letI : Algebra.FiniteType k (Hₙ (n + 1)) := widePVGroup_finiteType (P (n + 1))
  exact affineGroupQuotient_faithfullyFlat (t n) (ht n)

/-- The original strict Frobenius tower realizes the marked connected Hopf
models and the distinguished blocks of Proposition 3. -/
theorem exists_strictFrobeniusHopfTower : HasActualFrobeniusHopfTower strictNumericalValueAlgebra := by
  obtain ⟨d, F, P, _, _, hV, hD, hAll, hPhase, _, hCover⟩ :=
    exists_strictNumericalFrobeniusTower_with_infinity_and_coverage
  let f : strictInWideLaurent := ⟨restrictWide logIntegral_isWideEFunction,
    ⟨logIntegral, logIntegral_isStrictEFunction, 0, fun z => by simp⟩⟩
  exact actualFrobeniusHopfTower_of_cofinal F P strictNumericalValueAlgebra hV hD hAll
    (hCover f) hPhase

/-- The original broad Frobenius tower realizes the marked connected Hopf
models and the distinguished blocks of Proposition 3. -/
theorem exists_wideFrobeniusHopfTower : HasActualFrobeniusHopfTower wideNumericalValueAlgebra := by
  obtain ⟨d, F, P, _, _, hV, hD, hAll, hPhase, _, hCover⟩ :=
    exists_wideNumericalFrobeniusTower_with_infinity_and_coverage
  exact actualFrobeniusHopfTower_of_cofinal F P wideNumericalValueAlgebra hV hD hAll
    (hCover ⟨restrictWide logIntegral_isWideEFunction, by simp⟩) hPhase

end

end EValuesFactorization
