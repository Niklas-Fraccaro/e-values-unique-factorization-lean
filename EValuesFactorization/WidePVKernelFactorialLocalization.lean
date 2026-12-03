import EValuesFactorization.NumericalKernelFactorialLocalization
import EValuesFactorization.WidePVCharacterTensor

/-! The numerical charts and every factorial realization use the same
chosen sequence of original arithmetic stages. -/

namespace EValuesFactorization

noncomputable section

open Function WideE StrictEUnit WideEIntegralClosed
open scoped WideE TensorProduct

local notation "k₀" => WideE.AlgebraicComplex
local notation "B" => exponentialAlgebra

attribute [local instance] StrictEUnit.formalAmbientBaseAlgebra StrictEUnit.formalAmbientBaseTower
attribute [local instance 4000] widePVGroupCoordinateRing Algebra.toModule

local instance widePVFactorialCoefficientAlgebra : Algebra k₀ B := exponentialAlgebra.algebra

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {d : ℕ → ℕ} (F : ∀ n, BroadArithmeticFrame (Fin (d n)))
  (P : ∀ n, RamifiedFundamental (F n) 0)

local notation "Vₙ" => (fun n => wideFrobeniusAlgebra (F n))
local notation "Dₙ" => (fun n => wideStageValues (Vₙ n))
local notation "Hₙ" => (fun n => widePVGroup (P n))

local instance widePVFactorialStageHopf (n : ℕ) : HopfAlgebra k₀ (Hₙ n) := widePVGroupHopf (P n)
local instance widePVFactorialStageDomain (n : ℕ) : IsDomain (Hₙ n) := widePVGroup_isDomain (P n)
local instance widePVFactorialStageFiniteType (n : ℕ) : Algebra.FiniteType k₀ (Hₙ n) :=
  widePVGroup_finiteType (P n)

/-- The marked comparisons on the given Frobenius tower prove factoriality
of the localization of its actual numerical value algebra. -/
theorem scalarLocalization_factorial_of_widePVNumericalCharacterCovers
    (A : Subalgebra k₀ ℂ) (hB : B ≤ A) (hV : Monotone Vₙ)
    (hD : ∀ n, Dₙ n ≤ A) (cover : ∀ a : A, ∃ n, (a : ℂ) ∈ Dₙ n)
    (phase : ∀ b : k₀, ∃ n, wideLaurentExponential b ∈ Vₙ n ∧ wideLaurentExponential (-b) ∈ Vₙ n)
    (hUnits : ∀ x : A, IsUnit x → ∃ z : B, Subalgebra.inclusion hB z = x)
    (hRealized : ∀ (p : ∀ n, Dₙ n →ₐ[k₀] k₀)
      (_hP : ∀ n, (p (n + 1)).comp (Subalgebra.inclusion (wideStageValues_mono (hV n.le_succ))) = p n)
      (ev : ∀ n, Hₙ n →ₐ[k₀] ℂ) (hev : ∀ n, Injective (ev n))
      (_hEval : ∀ n x, ev n x = widePVActualNumericalEmbedding (P n) (p n) x)
      (classify : ∀ n (u : (Hₙ n)ˣ), IsAlgebraicScalarExp (ev n (u : Hₙ n))),
      HasNumericalCharacterKernelRealizations ev hev classify) :
    let f := (Subalgebra.inclusion hB).toRingHom
    letI : IsDomain (Localization (scalarDenominators f)) := IsLocalization.isDomain_of_le_nonZeroDivisors _
      (scalarDenominators_le_nonZeroDivisors (Subalgebra.inclusion_injective hB))
    UniqueFactorizationMonoid (Localization (scalarDenominators f)) := by
  let p₀ : Dₙ 0 →ₐ[k₀] k₀ := (Bialgebra.counitAlgHom k₀ (Hₙ 0)).comp (widePVValueAlgEquiv (P 0)).toAlgHom
  obtain ⟨i, p, _, hP, hi, hChart⟩ := exists_coherentWidePVNumericalCharts F P hV p₀
  obtain ⟨hopf, ev, j, hVal, hj, hCover, hStep, hEval⟩ :=
    exists_widePVNumericalHopfLimit F P A hV hD cover p i hChart
  let inc : B →+* A := (Subalgebra.inclusion hB).toRingHom
  have hinc (c : B) : (inc c : ℂ) = (c : ℂ) := rfl
  letI : HopfAlgebra k₀ A := hopf
  letI : Algebra k₀ A := hopf.toBialgebra.toAlgebra
  have hev : Injective ev := fun x y h =>
    Subtype.ext ((hVal x).symm.trans (h.trans (hVal y)))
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
  let eval (n : ℕ) := ev.comp (j n : Hₙ n →ₐ[k₀] A)
  have he (n : ℕ) (x : Hₙ n) : eval n x = widePVActualNumericalEmbedding (P n) (p n) x :=
    (hVal (j n x)).trans (hEval n x)
  have classify (n : ℕ) (u : (Hₙ n)ˣ) : IsAlgebraicScalarExp (eval n (u : Hₙ n)) := by
    rw [he]
    exact widePVActualNumericalEmbedding_unit (P n) (p n) u
  have coverV (b : k₀) : ∃ n, b ∈ numericalCharacterLattice (eval n) (classify n) := by
    obtain ⟨n, hn⟩ := phase b
    obtain ⟨χ, c, hc, hχ⟩ :=
      exists_widePVActualNormalizedGrouplike_with_phase (P n) (p n) b hn.1 hn.2
    refine ⟨n, Additive.ofMul χ, ?_⟩
    exact exponentialPhaseOfUnit_eq _ (classify n) χ.val hc ((he n (χ.val : Hₙ n)).trans hχ)
  exact scalarLocalization_factorial_of_numericalCharacterCovers ev hev j hj classify
    i hi hStep hCover coverV jB hjB (Subalgebra.inclusion_injective hB) hUnits
    (hRealized p hP eval (fun n => hev.comp (hj n)) he classify)

end

end EValuesFactorization
