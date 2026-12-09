import EValuesFactorization.ActualValueAlgebras
import EValuesFactorization.NumericalCharacterKernelHopfData
import EValuesFactorization.WidePVActualCharacterPhases
import EValuesFactorization.WidePVCoherentTower
import EValuesFactorization.WidePVNumericalHopfLimit

/-! The finite character kernels, with their original numerical maps, exhaust the
Hopf algebra of the right tensor factor of the value ring. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

local instance widePVCharacterKernelHopfCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance characterHopfStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) := widePVGroupHopf (P n)
local instance characterHopfStageDomain (n : ℕ) : IsDomain (Hₙ n) := widePVGroup_isDomain (P n)
local instance characterHopfStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

set_option maxHeartbeats 2600000 in
/-- The marked character-kernel tower uses compatible points on the original
numerical stages. -/
def HasWidePVCharacterKernelHopfTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ) : Prop :=
  letI : Algebra B A := (Subalgebra.inclusion hB).toRingHom.toAlgebra
  ∃ (p : ∀ n, Dₙ n →ₐ[k₀] k₀) (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ)
    (hev : ∀ n, Injective (ev n))
    (classify : ∀ n (u : (Hₙ n)ˣ), IsAlgebraicScalarExp (ev n (u : Hₙ n)))
    (i : ∀ n, Hₙ n →ₐc[k₀] Hₙ (n + 1)),
    (∀ n, ev n = widePVActualNumericalEmbedding (P n) (p n)) ∧
    (∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n) ∧
    (∀ n, (ev (n + 1)).comp (i n : Hₙ n →ₐ[k₀] Hₙ (n + 1)) = ev n) ∧
    ∃ j : ∀ n, Hₙ n → A,
      (∀ n x, (j n x : ℂ) = ev n x) ∧
      (∀ x : A, ∃ n y, j n y = x) ∧
      HasNumericalCharacterKernelHopfTower A j ev hev classify

set_option maxHeartbeats 6000000 in
/-- Construct the original numerical points and the injective Hopf tower of
the finite character kernels of either value ring. -/
theorem exists_widePVCharacterKernelHopfTower
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n) :
    HasWidePVCharacterKernelHopfTower F P A hB hV := by
  let p₀ : Dₙ 0 →ₐ[k₀] k₀ := (Bialgebra.counitAlgHom k₀ (Hₙ 0)).comp (widePVValueAlgEquiv (P 0)).toAlgHom
  obtain ⟨i, p, _, hp, hi, hChart⟩ := @exists_coherentWidePVNumericalCharts d F P hV p₀
  obtain ⟨hopf, ev, j, hVal, hj, hAll, hStep, hEval⟩ :=
    @exists_widePVNumericalHopfLimit d F P A hV hD cover p i hChart
  let inc : B →+* A := (Subalgebra.inclusion hB).toRingHom
  have hinc (c : B) : (inc c : ℂ) = (c : ℂ) := rfl
  letI : HopfAlgebra k₀ A := hopf
  letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
  have hev : Injective ev := fun x y h => Subtype.ext ((hVal x).symm.trans (h.trans (hVal y)))
  let jB : B →ₐ[k₀] A :=
    { toRingHom := inc
      commutes' := fun c => hev (by
        change ev (inc (algebraMap k₀ B c)) = ev (algebraMap k₀ A c)
        rw [ev.commutes, hVal, hinc]
        exact exponentialAlgebra.val.commutes c) }
  have hjB : ev.comp jB = exponentialAlgebra.val := by
    apply AlgHom.ext
    intro c
    change ev (jB c) = (c : ℂ)
    exact (hVal (jB c)).trans (hinc c)
  let evₙ (n : ℕ) := ev.comp (j n : Hₙ n →ₐ[k₀] A)
  have he (n : ℕ) : evₙ n = widePVActualNumericalEmbedding (P n) (p n) :=
    AlgHom.ext fun x => (hVal (j n x)).trans (hEval n x)
  have classify (n : ℕ) (u : (Hₙ n)ˣ) : IsAlgebraicScalarExp (evₙ n (u : Hₙ n)) := by
    rw [he n]
    exact widePVActualNumericalEmbedding_unit (P n) (p n) u
  have hPhase (a : k₀) : ∃ n, a ∈ numericalCharacterLattice (evₙ n) (classify n) := by
    obtain ⟨n, hPos, hNeg⟩ := phase a
    obtain ⟨χ, c, hc, hχ⟩ := exists_widePVActualNormalizedGrouplike_with_phase
      (F := F n) (Y := 0) (P n) (p n) a hPos hNeg
    exact ⟨n, Additive.ofMul χ, exponentialPhaseOfUnit_eq _ (classify n) χ.val hc
      ((DFunLike.congr_fun (he n) (χ.val : Hₙ n)).trans hχ)⟩
  have hOriginalStep (n : ℕ) :
      (evₙ (n + 1)).comp (i n : Hₙ n →ₐ[k₀] Hₙ (n + 1)) = evₙ n :=
    AlgHom.ext fun x => congrArg ev (DFunLike.congr_fun (hStep n) x)
  exact ⟨p, evₙ, fun n => hev.comp (hj n), classify, i, he, hp, hOriginalStep, (fun n => j n),
    (fun n x => (hVal (j n x)).symm), hAll,
    hasNumericalCharacterKernelHopfTower_of_stageEmbeddings (H := fun n => ↥(Hₙ n))
      ev hev i hi j hj hStep hAll classify hPhase jB hjB⟩

end

end EValuesFactorization
